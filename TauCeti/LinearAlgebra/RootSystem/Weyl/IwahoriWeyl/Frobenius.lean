/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.FrobeniusAxis
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Integrality
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.RootSystem.BaseChange.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionSubgroup

/-!
# Newton points of the Iwahori–Weyl group for an inner form of Frobenius

Let `P` be a root datum with a base `b`, and let the based automorphism `g` be the action of
Frobenius for a quasi-split reductive group. For an inner form of the group, Frobenius acts on the
apartment `V = ℚ ⊗ N` by an affine map `F` whose linear part is `v g`, with `v` in the Weyl group
`W`. It acts on the Iwahori–Weyl group `N ⋊ W` by the endomorphism `σ` that `F` realizes, and `F`
need not fix the origin.

This file determines which dominant vectors `ν` are Newton points of elements `w` of the
Iwahori–Weyl group whose translation part `w(0)` has a given class modulo the coroot lattice `ℤΦ^∨`.
Besides `g ν = ν`, the only condition is that

`w(0) + F(0) - ν ∈ ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`,

where the last sum is over the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`. To realize a given `ν`, one
uses an element `u` of the stabilizer of `ν` in `W` such that `u g` has no nonzero fixed vector in
that last sum.

## Main definitions

* `RootPairing.IsInnerFrobenius P g σ F`: the affine map `F` of finite order realizes `σ`, its
  linear part is `v g` with `v` in the Weyl group, and the roots are integral at `F 0`.

## Main results

* `RootPairing.IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup`: the quasi-split case, for `g` of
  finite order.
* `RootPairing.IsInnerFrobenius.tmul_add_sub_dominantNewtonPoint_mem`: for a based `g`, the dominant
  Newton point of every `w` satisfies the condition above.
* `RootPairing.IsInnerFrobenius.exists_dominantNewtonPoint_eq`: for a based `g`, every dominant `ν`
  with `g ν = ν` that satisfies the condition is the dominant Newton point of some `w`.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, §1 and §2.
* C.-L. Chai, *Newton polygons as lattice points*, Amer. J. Math. 122 (2000).
-/

public section

open Function Set Submodule TensorProduct TauCeti

namespace RootPairing

/-! ### Elliptic elements and the walls through a dominant vector -/

section Dominant

variable {ι K M N : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  [P.IsCrystallographic] {b : P.Base} {g : P.Aut} {ν : M}

namespace Base

omit [Finite ι] [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic] in
/-- A based automorphism fixing `ν` permutes the simple roots orthogonal to `ν`. -/
theorem indexEquiv_mem_image_val_wallIndices_iff (hg : g ∈ b.basedAut) (hν : g • ν = ν) (i : ι) :
    g.indexEquiv i ∈ Subtype.val '' P.wallIndices b ν ↔ i ∈ Subtype.val '' P.wallIndices b ν := by
  rw [mem_image_val_wallIndices, mem_image_val_wallIndices,
    b.mem_support_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp hg)]
  refine and_congr_right fun _ ↦ ?_
  have h := P.coroot'_smul g (g.indexEquiv i) ν
  rw [hν] at h
  rw [h, _root_.Equiv.symm_apply_apply]

/-- The simple reflections orthogonal to a dominant vector `ν` generate its stabilizer in the Weyl
group. -/
private theorem mem_closure_ofIdx_wallIndices_iff (hν : ν ∈ dominantChamber P b)
    {u : P.weylGroup} :
    u ∈ Subgroup.closure (weylGroup.ofIdx P '' (Subtype.val '' P.wallIndices b ν)) ↔ u • ν = ν := by
  have := b.isReduced
  rw [image_ofIdx_wallIndices, ← stabilizer_eq_closure_wallReflections P b hν,
    MulAction.mem_stabilizer_iff]

/-- Let `g` be a based automorphism and `ν` dominant. If the affine transformation
`y ↦ u g y + a`, with `u` in the Weyl group, translates some `y` by `ν` and its linear part fixes
`ν`, then `g` fixes `ν` and `a - ν` lies in `ℤΦ + (1 - g) V + ∑ K αⱼ`, for the simple roots `αⱼ`
orthogonal to `ν`. -/
theorem sub_mem_displacementSubgroup_of_smul_smul_add_eq (hg : g ∈ b.basedAut)
    (hν : ν ∈ dominantChamber P b) {u : P.weylGroup} (hu : u • g • ν = ν) {a y : M}
    (hy : u • g • y + a = y + ν) :
    g • ν = ν ∧ a - ν ∈ P.displacementSubgroup g (Subtype.val '' P.wallIndices b ν) := by
  have := b.isReduced
  have hgdom : g • ν ∈ dominantChamber P b := by
    have h := Set.smul_mem_smul_set (a := g) hν
    rwa [smul_dominantChamber, map_eq_of_mem_basedAut hg] at h
  have hgν : g • ν = ν :=
    (smul_eq_self_of_smul_mem_dominantChamber P b u hgdom (hu.symm ▸ hν)).symm.trans hu
  refine ⟨hgν, ?_⟩
  rw [hgν] at hu
  have hmem := weylGroup.smul_sub_mem_span_of_mem_closure_ofIdx
    ((mem_closure_ofIdx_wallIndices_iff hν).mpr hu) (g • y)
  have h : a - ν = (y - g • y) - (u • g • y - g • y) := by
    rw [sub_sub_sub_cancel_right, sub_eq_sub_iff_add_eq_add, add_comm, hy]
  rw [h]
  exact sub_mem (sub_smul_mem_displacementSubgroup y) (mem_displacementSubgroup_of_mem_span hmem)

/-- Let the based automorphism `g` fix the dominant vector `ν`, and let `V_J` be the span of the
simple roots orthogonal to `ν`. There is an element `u` of the stabilizer of `ν` in the Weyl group
such that for every `a ∈ (1 - g) V + V_J` the affine transformation `y ↦ u g y + a` has a fixed
point. -/
theorem exists_smul_eq_forall_exists_smul_smul_add_eq (hg : g ∈ b.basedAut)
    (hν : ν ∈ dominantChamber P b) (hgν : g • ν = ν) :
    ∃ u : P.weylGroup, u • ν = ν ∧ ∀ e, ∀ s ∈ span K (P.root '' (Subtype.val '' P.wallIndices b ν)),
      ∃ y, u • g • y + ((e - g • e) + s) = y := by
  obtain ⟨u, hu, hell⟩ :=
    P.exists_mem_closure_ofIdx_forall_smul_smul_eq_self (Subtype.val '' P.wallIndices b ν) g
  refine ⟨u, (mem_closure_ofIdx_wallIndices_iff hν).mp hu, fun e s hs ↦ ?_⟩
  set V := span K (P.root '' (Subtype.val '' P.wallIndices b ν))
  have hgV {t : M} (ht : t ∈ V) : g • t ∈ V := by
    refine (span_le (p := V.comap (DistribSMul.toLinearMap K M g))).mpr ?_ ht
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨g.indexEquiv i, (indexEquiv_mem_image_val_wallIndices_iff hg hgν i).mpr hi,
      Equiv.root_indexEquiv_eq_smul _ i g⟩
  have hdisp (y : M) : u • y - y ∈ V := weylGroup.smul_sub_mem_span_of_mem_closure_ofIdx hu y
  -- The map `t ↦ t - u g t` is injective, hence surjective, on `V_J`.
  let T : V →ₗ[K] V := (LinearMap.id - DistribSMul.toLinearMap K M u ∘ₗ
    DistribSMul.toLinearMap K M g).restrict (p := V) (q := V) fun t ht ↦ by
      have h := add_mem (hdisp (g • t)) (hgV ht)
      rw [sub_add_cancel] at h
      exact sub_mem ht h
  have hT (t : V) : (T t : M) = t - u • g • (t : M) := rfl
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K ((toFinite _).image _)
  have hinj : Injective T := (injective_iff_map_eq_zero T).mpr fun t ht ↦
    Subtype.ext (hell t t.property (sub_eq_zero.mp ((hT t).symm.trans congr($ht))).symm)
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.mp hinj
    ⟨s + (u • g • e - g • e), add_mem hs (hdisp _)⟩
  refine ⟨e + t, ?_⟩
  have ht' : (t : M) - u • g • (t : M) = s + (u • g • e - g • e) := (hT t).symm.trans congr($ht)
  rw [smul_add, smul_add, ← sub_eq_zero, ← sub_eq_zero.mpr ht'.symm]
  abel

end Base

end Dominant

/-! ### The affine action of an inner Frobenius -/

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Inner forms of an affine Frobenius.** Let `g` be an automorphism of the root datum `P`, for
instance the action of Frobenius for a quasi-split group. An affine map `F` of `ℚ ⊗ N` of finite
order realizes the endomorphism `σ` of the Iwahori–Weyl group `N ⋊ W` **as an inner form of `g`** if
its linear part is `v g` with `v` in the Weyl group, and if every root takes an integral value at
`F 0`. In other words, `F` is `g` followed by an element of the extended affine Weyl group of the
adjoint group. -/
structure IsInnerFrobenius (P : RootPairing ι ℤ M N) (g : P.Aut)
    (σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup)
    (F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N) : Prop extends
    P.extendedAffineWeylGroup.subtype.IsAffineFrobenius σ F where
  /-- The linear part of `F` is `v g` with `v` in the Weyl group. -/
  exists_linear_eq : ∃ v : (P.flip.baseChange ℚ).weylGroup, ∀ y,
    F.linear y = v • Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P g) • y
  /-- The roots take integral values at `F 0`. -/
  exists_coroot'_eq : ∀ i, ∃ n : ℤ, (P.flip.baseChange ℚ).coroot' i (F 0) = n

namespace IsInnerFrobenius

variable {P : RootPairing ι ℤ M N} {g : P.Aut}
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

local notation "gQ" => Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P g)

/-- An element of the Iwahori–Weyl group acts on `ℚ ⊗ N` by an element of the Weyl group followed by
its translation part. -/
private theorem exists_weylGroup_baseChange_apply (w : P.extendedAffineWeylGroup) :
    ∃ w' : (P.flip.baseChange ℚ).weylGroup,
      (∀ y, w.val.linear.toLinearMap.baseChange ℚ y = w' • y) ∧
        ∀ y, w.val.toAffineMap.baseChange ℚ y = w' • y + 1 ⊗ₜ w.val 0 := by
  obtain ⟨u, hu⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp w.property).1
  have h (y : ℚ ⊗[ℤ] N) :
      w.val.linear.toLinearMap.baseChange ℚ y = weylGroupTensorEquiv P.flip ℚ u • y := by
    induction y using TensorProduct.inductionOn with
    | tmul a x =>
      rw [weylGroupTensorEquiv_smul_tmul, hu, LinearMap.baseChange_tmul,
        LinearEquiv.coe_toLinearMap]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  exact ⟨_, h, fun y ↦ by rw [AffineMap.baseChange_apply]; exact congr($(h y) + _)⟩

/-- Every element of the Weyl group and every translation part come from an element of the
Iwahori–Weyl group. -/
private theorem exists_baseChange_apply_eq (u : (P.flip.baseChange ℚ).weylGroup) (x : N) :
    ∃ w : P.extendedAffineWeylGroup, w.val 0 = x ∧
      (∀ y, w.val.linear.toLinearMap.baseChange ℚ y = u • y) ∧
        ∀ y, w.val.toAffineMap.baseChange ℚ y = u • y + 1 ⊗ₜ x := by
  let w₀ : N ≃ₗ[ℤ] N := Equiv.weightHom P.flip ((weylGroupTensorEquiv P.flip ℚ).symm u)
  have hw₀ : w₀ ∈ Subgroup.closure (range P.coreflection) := by
    rw [funext P.coreflection_eq_flip_reflection, ← P.flip.range_weylGroup_weightHom]
    exact ⟨_, rfl⟩
  let w : N ≃ᵃ[ℤ] N := AffineEquiv.constVAdd ℤ N x * w₀.toAffineEquiv
  have hx : w 0 = x := by simp [w]
  have hlin : w.linear = w₀ := LinearEquiv.ext fun t ↦
    add_right_cancel ((w.apply_eq_linear_add t).symm.trans (by simp [w, add_comm]))
  have h (y : ℚ ⊗[ℤ] N) : w.linear.toLinearMap.baseChange ℚ y = u • y := by
    induction y using TensorProduct.inductionOn with
    | tmul a t =>
      rw [weylGroupTensorEquiv_symm_smul_tmul, LinearMap.baseChange_tmul,
        LinearEquiv.coe_toLinearMap, hlin, Equiv.weightHom_apply_eq_smul, Subgroup.smul_def]
    | add t t' ht ht' => rw [map_add, ht, ht', smul_add]
  exact ⟨⟨w, mul_mem (by simp) (P.toAffineEquiv_mem_extendedAffineWeylGroup hw₀)⟩, hx, h,
    fun y ↦ by rw [AffineMap.baseChange_apply]; exact congr($(h y) + 1 ⊗ₜ $hx)⟩

/-- The roots take integral values at the vectors `1 ⊗ x`. -/
private theorem exists_coroot'_one_tmul_eq (x : N) (i : ι) :
    ∃ n : ℤ, (P.flip.baseChange ℚ).coroot' i (1 ⊗ₜ x) = n :=
  ⟨P.flip.coroot' i x, by simp⟩

/-- **The quasi-split case.** An automorphism `g` of finite order, acting linearly on `ℚ ⊗ N`,
realizes its own conjugation action on the Iwahori–Weyl group. -/
theorem of_eq_conjExtendedAffineWeylGroup (hg : IsOfFinOrder g)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup g f) :
    P.IsInnerFrobenius g σ (DistribSMul.toLinearMap ℚ (ℚ ⊗[ℤ] N) gQ).toAffineMap where
  exists_iterate_eq_id := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    refine ⟨n, hn.ne', funext fun y ↦ ?_⟩
    have h1 : (gQ ^ n) • y = y := by rw [← map_pow, ← map_pow, h, map_one, map_one, one_smul]
    exact (congrFun (smul_iterate gQ n) y).trans h1
  map_apply f y := by
    have hf (x : N) : (σ f).val (g.coweightEquiv.symm x) = g.coweightEquiv.symm (f.val x) := by
      rw [hσ, conjExtendedAffineWeylGroup_apply_coweightEquiv_symm]
    have h0 : (σ f).val 0 = g.coweightEquiv.symm (f.val 0) := by simpa using hf 0
    have hlin (x : N) :
        (σ f).val.linear (g.coweightEquiv.symm x) = g.coweightEquiv.symm (f.val.linear x) := by
      have h1 := hf x
      rw [(σ f).val.apply_eq_linear_add, f.val.apply_eq_linear_add, map_add _ (f.val.linear x),
        h0] at h1
      exact add_right_cancel h1
    have h (y : ℚ ⊗[ℤ] N) : (σ f).val.linear.toLinearMap.baseChange ℚ (gQ • y) =
        gQ • f.val.linear.toLinearMap.baseChange ℚ y := by
      induction y using TensorProduct.inductionOn with
      | tmul a x => simp [hlin]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    rw [AffineMap.baseChange_apply, AffineMap.baseChange_apply]
    simp [h, h0]
  exists_linear_eq := ⟨1, fun y ↦ by simp⟩
  exists_coroot'_eq i := ⟨0, by simp⟩

/-- Every element of the Iwahori–Weyl group has a twisted norm which is a translation. -/
theorem exists_isNormTranslation [Finite ι] (h : P.IsInnerFrobenius g σ F) (b : P.Base)
    (w : P.extendedAffineWeylGroup) :
    ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x := by
  have : P.IsReduced := b.isReduced
  have := P.finite_weylGroup_of_base b
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have := HasUniqueDiv.of_isTorsionFree ℤ N
  exact RootPairing.exists_isNormTranslation (h.mem_periodicPts Subtype.val_injective w)

variable [Finite ι] [P.flip.IsReduced] {b : P.Base}

/-- **The Newton point is constrained by the Kottwitz class.** For an inner form `F` of the based
automorphism `g`, the dominant Newton point `ν` of `w` is fixed by `g`, and `w(0) + F(0) - ν` lies
in `ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`, for the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`. -/
theorem tmul_add_sub_dominantNewtonPoint_mem (h : P.IsInnerFrobenius g σ F) (hg : g ∈ b.basedAut)
    (w : P.extendedAffineWeylGroup) :
    gQ • b.dominantNewtonPoint σ w = b.dominantNewtonPoint σ w ∧
      1 ⊗ₜ w.val 0 + F 0 - b.dominantNewtonPoint σ w ∈
        (P.flip.baseChange ℚ).displacementSubgroup gQ (Subtype.val ''
          (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)) := by
  have hgQ : gQ ∈ (b.flip.baseChange ℚ).basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hg)
  obtain ⟨v, hv⟩ := h.exists_linear_eq
  obtain ⟨w', hw', hw''⟩ := exists_weylGroup_baseChange_apply w
  obtain ⟨hfix, y, hy⟩ := (h.newtonPoint_eq_iff
    (h.exists_isNormTranslation b w)).mp rfl
  set ν₀ := P.extendedAffineWeylGroup.subtype.newtonPoint σ w with hν₀
  -- Conjugate by an element `u` of the Weyl group which makes the Newton point dominant.
  obtain ⟨u, hu⟩ := (P.flip.baseChange ℚ).dominantRepresentative_mem_orbit (b.flip.baseChange ℚ) ν₀
  replace hu : u • ν₀ = b.dominantNewtonPoint σ w := by
    rw [Base.dominantNewtonPoint_def]
    exact hu
  have hconj (t : ℚ ⊗[ℤ] N) : (u * w' * v * ⟨gQ * u⁻¹ * gQ⁻¹,
      weylGroup_normal.conj_mem _ (inv_mem u.property) _⟩ : (P.flip.baseChange ℚ).weylGroup) •
        gQ • u • t = u • w' • v • gQ • t := by
    simp only [Subgroup.smul_def, ← mul_smul]
    congr 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [Subgroup.subtype_apply, hw', hv] at hfix
  rw [Subgroup.subtype_apply, hw'', F.apply_eq_linear_add_apply_zero, hv, smul_add] at hy
  have key := Base.sub_mem_displacementSubgroup_of_smul_smul_add_eq hgQ
    (b.dominantNewtonPoint_mem_dominantChamber σ w)
    (u := u * w' * v * ⟨gQ * u⁻¹ * gQ⁻¹, weylGroup_normal.conj_mem _ (inv_mem u.property) _⟩)
    (by rw [← hu, hconj, hfix]) (a := u • (w' • F 0 + 1 ⊗ₜ w.val 0)) (y := u • y)
    (by rw [hconj, ← smul_add, ← add_assoc, hy, smul_add, hu])
  refine ⟨key.1, ?_⟩
  -- The Weyl group moves the integral vectors `F 0` and `1 ⊗ w(0)` by elements of `ℤΦ^∨`.
  have h₁ := weylGroup.smul_sub_mem_rootSpan_int h.exists_coroot'_eq (u * w')
  have h₂ := weylGroup.smul_sub_mem_rootSpan_int (exists_coroot'_one_tmul_eq (P := P) (w.val 0)) u
  have hsum : 1 ⊗ₜ w.val 0 + F 0 - b.dominantNewtonPoint σ w =
      (u • (w' • F 0 + 1 ⊗ₜ w.val 0) - b.dominantNewtonPoint σ w) -
        (((u * w') • F 0 - F 0) + (u • (1 : ℚ) ⊗ₜ w.val 0 - 1 ⊗ₜ w.val 0)) := by
    rw [smul_add, mul_smul]
    abel
  rw [hsum]
  exact sub_mem key.2 (mem_displacementSubgroup_of_mem_rootSpan (add_mem h₁ h₂))

/-- **Realization of Newton points.** Let `F` be an inner form of the based automorphism `g`, and
let `ν` be dominant and fixed by `g`. If `x + F(0) - ν` lies in `ℤΦ^∨ + (1 - g) V + ∑ ℚ αⱼ^∨`, for
the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`, then `ν` is the dominant Newton point of an element of
the Iwahori–Weyl group whose translation part is `x` modulo the coroot lattice. -/
theorem exists_dominantNewtonPoint_eq (h : P.IsInnerFrobenius g σ F) (hg : g ∈ b.basedAut)
    {ν : ℚ ⊗[ℤ] N} (hν : ν ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ))
    (hgν : gQ • ν = ν) {x : N}
    (hx : 1 ⊗ₜ x + F 0 - ν ∈ (P.flip.baseChange ℚ).displacementSubgroup gQ
      (Subtype.val '' (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) ν)) :
    ∃ w : P.extendedAffineWeylGroup, w.val 0 - x ∈ P.corootSpan ℤ ∧
      b.dominantNewtonPoint σ w = ν := by
  have hgQ : gQ ∈ (b.flip.baseChange ℚ).basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hg)
  obtain ⟨v, hv⟩ := h.exists_linear_eq
  obtain ⟨u, hu, hfix⟩ := Base.exists_smul_eq_forall_exists_smul_smul_add_eq hgQ hν hgν
  obtain ⟨q, hq, e, s, hs, hsum⟩ := mem_displacementSubgroup.mp hx
  obtain ⟨y, hy⟩ := hfix e s hs
  obtain ⟨q', hq', rfl⟩ := mem_rootSpan_baseChange_iff.mp hq
  obtain ⟨z', hz', hz⟩ := mem_rootSpan_baseChange_iff.mp
    (weylGroup.smul_sub_mem_rootSpan_int h.exists_coroot'_eq (u * v⁻¹))
  -- The element `w` with linear part `u v⁻¹` and translation part `x - q' - z'`.
  obtain ⟨w, hw0, hlin, hw⟩ := exists_baseChange_apply_eq (P := P) (u * v⁻¹) (x - q' - z')
  refine ⟨w, ?_, ?_⟩
  · have h0 : w.val 0 - x = -(q' + z') := by
      rw [hw0]
      abel
    exact h0 ▸ neg_mem (add_mem hq' hz')
  have hnewton : P.extendedAffineWeylGroup.subtype.newtonPoint σ w = ν := by
    refine (h.newtonPoint_eq_iff (h.exists_isNormTranslation b w)).mpr
      ⟨?_, y, ?_⟩
    · rw [Subgroup.subtype_apply, hlin, hv, mul_smul, inv_smul_smul, hgν, hu]
    · rw [Subgroup.subtype_apply, hw, F.apply_eq_linear_add_apply_zero, hv, smul_add, mul_smul u,
        inv_smul_smul, tmul_sub, tmul_sub, hz]
      refine Eq.trans ?_ (congrArg (· + ν) hy)
      rw [eq_sub_of_add_eq' hsum]
      abel
  rw [Base.dominantNewtonPoint_def, hnewton, dominantRepresentative_eq_self_iff.mpr hν]

end IsInnerFrobenius

end RootPairing
