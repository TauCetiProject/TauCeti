/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Conjugation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Semidirect
import Mathlib.Data.Int.Interval
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Wall
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Length on extended affine Weyl groups

Multiplication identifies the extended affine Weyl group with `W_aff ⋊ Ω`, where `Ω` stabilizes
the fundamental alcove. Its length is the Coxeter length of the first factor. More generally
the same construction applies to every intermediate lattice between the coroot and coweight
lattices.

The length counts the affine root hyperplanes separating the fundamental alcove from its image
(`RootPairing.Base.extendedAffineLength_eq_ncard`), which gives the Iwahori–Matsumoto length formula
(`RootPairing.Base.extendedAffineLength_eq_sum_toNat`). Written out for an element `x t_v y` with
`x` and `y` in the finite Weyl group
(`RootPairing.Base.extendedAffineLength_eq_sum_toNat_of_eq_mul`), the formula shows that length is
additive when a dominant translation is split into two dominant translations which are regular
enough for `x` and `y` (`RootPairing.Base.extendedAffineLength_mul_of_eq_mul`). Conjugation by `Ω`
preserves the length of the affine Weyl group, since it preserves the number of separating affine
root hyperplanes. Consequently it permutes the simple reflections.

Some authors take the opposite `-A` of the fundamental alcove `A` as the base alcove. The length for
`-A` is the function `f ↦ ℓ(ι f ι)`, where `ι` is `-1`
(`RootPairing.Base.extendedAffineLength_conjExtendedAffineWeylGroup_neg_eq_ncard`).

The length is subadditive (`RootPairing.Base.extendedAffineLength_mul_le`) and invariant under
conjugation by the based automorphisms
(`RootPairing.Base.extendedAffineLength_conjExtendedAffineWeylGroup`), which permute the affine
simple reflections (`RootPairing.Base.conjExtendedAffineWeylGroup_extendedAffineSimple`). Left
multiplication by the reflection in a wall lowers the length by one when the wall separates the
fundamental alcove from its image
(`RootPairing.Base.extendedAffineLength_extendedAffineSimple_mul_add_one`). In general
multiplication by an affine simple reflection on either side changes the length by one
(`RootPairing.Base.extendedAffineLength_extendedAffineSimple_mul` and
`RootPairing.Base.extendedAffineLength_mul_extendedAffineSimple`).

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.3.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Set Function TauCeti

namespace RootPairing

namespace Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [DecidableEq ι] (b : P.Base)

/-- Conjugation by an alcove stabilizer preserves affine Coxeter length. -/
theorem affineWeylCoxeterSystem_length_conj
    (ω : P.fundamentalAlcoveStabilizer b) (w : P.affineWeylGroup) :
    b.affineWeylCoxeterSystem.length
      (P.affineWeylGroup.normalizerMonoidHom
        (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω) w) =
      b.affineWeylCoxeterSystem.length w := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  have hω := (P.mem_fundamentalAlcoveStabilizer b).mp ω.property
  have hωx : ω.val x ∈ fundamentalAlcove P b := hω.2 ▸ mem_image_of_mem _ hx
  rw [b.affineWeylCoxeterSystem_length hωx, b.affineWeylCoxeterSystem_length hx]
  simpa [AffineEquiv.inv_def] using
    P.ncard_separatingAffineRoots_apply_of_mem_extendedAffineWeylGroup hω.1
      x ((w : N ≃ᵃ[R] N) x)

/-- Conjugation by an alcove stabilizer permutes the affine simple reflections. -/
theorem image_conj_range_affineWeylCoxeterSystem_simple
    (ω : P.fundamentalAlcoveStabilizer b) :
    let e := P.affineWeylGroup.normalizerMonoidHom
      (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b) ω)
    e '' range b.affineWeylCoxeterSystem.simple = range b.affineWeylCoxeterSystem.simple := by
  intro e
  have hlen := b.affineWeylCoxeterSystem_length_conj ω
  ext w
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := b.affineWeylCoxeterSystem.length_eq_one_iff.mp
      ((hlen _).trans (b.affineWeylCoxeterSystem.length_simple k))
    exact ⟨j, hj.symm⟩
  · rintro ⟨k, rfl⟩
    have h : b.affineWeylCoxeterSystem.length
        (e.symm (b.affineWeylCoxeterSystem.simple k)) = 1 := by
      rw [← hlen, e.apply_symm_apply, b.affineWeylCoxeterSystem.length_simple]
    obtain ⟨j, hj⟩ := b.affineWeylCoxeterSystem.length_eq_one_iff.mp h
    exact ⟨_, ⟨j, hj.symm⟩, e.apply_symm_apply _⟩

variable [Archimedean R]

/-- Length on the extended affine Weyl group: the Coxeter length of the affine factor in
`W_ext = W_aff ⋊ Ω`. -/
noncomputable def extendedAffineLength (f : P.extendedAffineWeylGroup) : ℕ :=
  b.affineWeylCoxeterSystem.length ((P.extendedAffineWeylGroupMulEquiv b).symm f).left

/-- The affine factor computes extended affine length. -/
theorem extendedAffineLength_def (f : P.extendedAffineWeylGroup) :
    b.extendedAffineLength f =
      b.affineWeylCoxeterSystem.length ((P.extendedAffineWeylGroupMulEquiv b).symm f).left :=
  (rfl)

/-- The length of `wω` is the Coxeter length of `w`. -/
@[simp]
theorem extendedAffineLength_mulEquiv
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineLength (P.extendedAffineWeylGroupMulEquiv b x) =
      b.affineWeylCoxeterSystem.length x.left := by
  simp [extendedAffineLength]

/-- Extended affine length restricts to Coxeter length on the affine Weyl subgroup. -/
@[simp]
theorem extendedAffineLength_inclusion_affineWeylGroup (w : P.affineWeylGroup) :
    b.extendedAffineLength
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w) =
      b.affineWeylCoxeterSystem.length w := by
  rw [inclusion_affineWeylGroup_eq_mulEquiv_inl b, extendedAffineLength_mulEquiv,
    SemidirectProduct.left_inl]

/-- The length of `w f`, for `w` in the affine Weyl group, is the Coxeter length of the product of
`w` and the affine factor of `f`. -/
theorem extendedAffineLength_inclusion_affineWeylGroup_mul (w : P.affineWeylGroup)
    (f : P.extendedAffineWeylGroup) :
    b.extendedAffineLength
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup w * f) =
      b.affineWeylCoxeterSystem.length
        (w * ((P.extendedAffineWeylGroupMulEquiv b).symm f).left) := by
  rw [extendedAffineLength_def, map_mul, inclusion_affineWeylGroup_eq_mulEquiv_inl b,
    MulEquiv.symm_apply_apply]
  simp

/-- Length vanishes exactly on the stabilizer of the fundamental alcove. -/
@[simp]
theorem extendedAffineLength_eq_zero_iff (f : P.extendedAffineWeylGroup) :
    b.extendedAffineLength f = 0 ↔ (f : N ≃ᵃ[R] N) ∈ P.fundamentalAlcoveStabilizer b := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  rw [extendedAffineLength_mulEquiv, b.affineWeylCoxeterSystem.length_eq_zero_iff]
  constructor
  · intro h
    simpa only [coe_extendedAffineWeylGroupMulEquiv_apply, h, OneMemClass.coe_one, one_mul]
      using x.right.property
  · intro h
    have hx : (x.left : N ≃ᵃ[R] N) ∈ P.fundamentalAlcoveStabilizer b := by
      have hm := mul_mem h (inv_mem x.right.property)
      simpa using hm
    have hm : (x.left : N ≃ᵃ[R] N) ∈
        P.affineWeylGroup ⊓ P.fundamentalAlcoveStabilizer b := ⟨x.left.property, hx⟩
    rw [affineWeylGroup_inf_fundamentalAlcoveStabilizer, Subgroup.mem_bot] at hm
    exact Subtype.ext hm

/-- The length of an extended affine Weyl element is the number of affine root hyperplanes
separating the fundamental alcove from its image. -/
theorem extendedAffineLength_eq_ncard (f : P.extendedAffineWeylGroup) {x : N}
    (hx : x ∈ fundamentalAlcove P b) :
    b.extendedAffineLength f =
      (P.separatingAffineRoots x ((f : N ≃ᵃ[R] N) x)).ncard := by
  obtain ⟨g, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  have hω := (P.mem_fundamentalAlcoveStabilizer b).mp g.right.property
  have hωx : g.right.val x ∈ fundamentalAlcove P b := hω.2 ▸ mem_image_of_mem _ hx
  rw [extendedAffineLength_mulEquiv, b.affineWeylCoxeterSystem_length hωx,
    separatingAffineRoots_eq_of_mem_fundamentalAlcove hωx hx,
    coe_extendedAffineWeylGroupMulEquiv_apply, AffineEquiv.coe_mul, comp_apply]

/-- **The length for the base alcove `-A`**, opposite to the fundamental alcove `A`, is the length
after conjugation by `-1`: this is the number of affine root hyperplanes separating `-A` from its
image under `f`. -/
theorem extendedAffineLength_conjExtendedAffineWeylGroup_neg_eq_ncard
    (f : P.extendedAffineWeylGroup) {x : N} (hx : x ∈ fundamentalAlcove P b) :
    b.extendedAffineLength (P.conjExtendedAffineWeylGroup (Equiv.neg P) f) =
      (P.separatingAffineRoots (-x) ((f : N ≃ᵃ[R] N) (-x))).ncard := by
  have hval : (P.conjExtendedAffineWeylGroup (Equiv.neg P) f : N ≃ᵃ[R] N) x =
      -(f : N ≃ᵃ[R] N) (-x) := by
    rw [coe_conjExtendedAffineWeylGroup_apply, ← map_inv, Equiv.neg_inv]
    simp
  -- `αⱼ - k` separates `x` from `-f(-x)` exactly when `-αⱼ - k` separates `-x` from `f(-x)`.
  rw [b.extendedAffineLength_eq_ncard _ hx, hval, ← ncard_image_of_injective _
    ((Equiv.neg P).indexEquiv.prodCongr (.refl ℤ)).injective, Equiv.image_eq_preimage_symm]
  congr 1
  ext p
  simp

/-- **The Iwahori–Matsumoto length formula.** Let `f` be an element of the extended affine Weyl
group with `αⱼ ∘ f = α_{π j} + mⱼ`, and let `nⱼ` be `0` for a positive root `αⱼ` and `-1` for a
negative one, so that `αⱼ` takes values between `nⱼ` and `nⱼ + 1` on the fundamental alcove. Then
the length of `f` is the sum over all roots of the positive parts of `nⱼ - n_{π j} - mⱼ`. -/
theorem extendedAffineLength_eq_sum_toNat [Fintype ι] [DecidablePred b.IsPos]
    (f : P.extendedAffineWeylGroup) {π : ι → ι} {m : ι → ℤ}
    (hf : ∀ j x, P.root' j ((f : N ≃ᵃ[R] N) x) = P.root' (π j) x + m j) :
    b.extendedAffineLength f =
      ∑ j, ((if b.IsPos j then 0 else -1) - (if b.IsPos (π j) then 0 else -1) - m j).toNat := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  set n : ι → ℤ := fun j ↦ if b.IsPos j then 0 else -1
  have hn (j : ι) : (n j : R) < P.root' j x ∧ P.root' j x < n j + 1 := by
    by_cases hj : b.IsPos j
    · simpa [n, hj] using (mem_fundamentalAlcove_iff_forall_isPos.mp hx) j hj
    · simpa [n, hj] using ⟨neg_one_lt_root'_of_mem_fundamentalAlcove hx j,
        root'_neg_of_not_isPos ((mem_fundamentalAlcove P b).mp hx).1 hj⟩
  -- The affine root `αⱼ - k` separates `x` from `f x` exactly when `n_{π j} + mⱼ < k ≤ nⱼ`.
  have hsep : P.separatingAffineRoots x ((f : N ≃ᵃ[R] N) x) =
      ((Finset.univ.sigma fun j ↦ Finset.Ioc (n (π j) + m j) (n j)).map
        (Equiv.sigmaEquivProd ι ℤ).toEmbedding : Set (ι × ℤ)) := by
    ext ⟨j, k⟩
    have h₁ : (k : R) < P.root' j x ↔ k ≤ n j := by
      refine ⟨fun h ↦ Int.lt_add_one_iff.mp ?_, fun h ↦ (Int.cast_le.mpr h).trans_lt (hn j).1⟩
      exact_mod_cast h.trans (hn j).2
    have h₂ : P.root' (π j) x + m j < k ↔ n (π j) + m j < k := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact_mod_cast (add_lt_add_left (hn (π j)).1 (m j : R)).trans h
      · have h' : (n (π j) : R) + 1 + m j ≤ k := by
          exact_mod_cast (by omega : n (π j) + 1 + m j ≤ k)
        exact (add_lt_add_left (hn (π j)).2 (m j : R)).trans_le h'
    simp [hf, h₁, h₂, and_comm]
  rw [b.extendedAffineLength_eq_ncard f hx, hsep, Set.ncard_coe_finset, Finset.card_map,
    Finset.card_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.card_Ioc, sub_sub]

/-- **The length of `x t_v y`**, for `x` and `y` in the finite Weyl group and `t_v` the translation
by `v`: the sum over all roots `αᵢ` of the positive parts of `n_{x i} - n_{y⁻¹ i} - αᵢ(v)`, where
`nⱼ` is `0` for a positive root `αⱼ` and `-1` for a negative one. -/
theorem extendedAffineLength_eq_sum_toNat_of_eq_mul [Fintype ι] [DecidablePred b.IsPos]
    {f : P.extendedAffineWeylGroup} {x y : P.weylGroup} {v : N}
    (hf : (f : N ≃ᵃ[R] N) = P.coweightAffineHom x * AffineEquiv.constVAdd R N v *
      P.coweightAffineHom y) {m : ι → ℤ} (hm : ∀ i, P.root' i v = m i) :
    b.extendedAffineLength f = ∑ i, ((if b.IsPos (P.weylGroupToPerm x i) then 0 else -1) -
      (if b.IsPos (P.weylGroupToPerm y⁻¹ i) then 0 else -1) - m i).toNat := by
  rw [b.extendedAffineLength_eq_sum_toNat f (π := P.weylGroupToPerm (y⁻¹ * x⁻¹))
    (m := m ∘ P.weylGroupToPerm x⁻¹) fun j z ↦ ?_, ← (P.weylGroupToPerm x).sum_comp]
  · simp [Equiv.Perm.inv_def]
  · simp [hf, ← hm, Equiv.root'_coweightEquiv_symm_apply, Equiv.Perm.inv_def,
      add_comm]

omit [Nonempty ι] [P.IsIrreducible] [DecidableEq ι] [Archimedean R] in
/-- The summands of the length formula for `x t_{μ + r} y`, `x t_μ u` and `u⁻¹ t_r y` at each root
add up: the integers whose positive parts are taken for the last two are both nonpositive at a
positive root, and change sign with the root. -/
private lemma toNat_sub_sub_add_eq_of_mem_dominantChamber [DecidablePred b.IsPos]
    {x u y : P.weylGroup} {μ r : N} {m k : ι → ℤ} (hm : ∀ i, P.root' i μ = m i)
    (hk : ∀ i, P.root' i r = k i) (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hr : r ∈ dominantChamber P.flip b.flip)
    (hx : ∀ i, b.IsPos i → P.root' i μ = 0 → ¬ b.IsPos (P.weylGroupToPerm x i))
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i r ≠ 0) (i : ι) :
    let n (w : P.weylGroup) (j : ι) : ℤ := if b.IsPos (P.weylGroupToPerm w j) then 0 else -1
    (n x i - n y⁻¹ i - (m i + k i)).toNat =
      (n x i - n u⁻¹ i - m i).toNat + (n u⁻¹ i - n y⁻¹ i - k i).toNat := by
  intro n
  have := P.flip_isReduced
  let := P.indexNeg
  have hneg (w : P.weylGroup) (i : ι) : n w (-i) = -1 - n w i := by
    simp only [n, P.weylGroupToPerm_neg, IsPos.neg_iff_not]
    split_ifs <;> simp
  have hdom {v : N} {l : ι → ℤ} (hl : ∀ i, P.root' i v = l i)
      (hv : v ∈ dominantChamber P.flip b.flip) (i : ι) : l (-i) = -l i ∧ (b.IsPos i → 0 ≤ l i) := by
    refine ⟨Int.cast_injective (α := R) ?_, fun hi ↦ ?_⟩
    · rw [← hl, P.indexNeg_neg, P.root'_reflectionPerm_self, LinearMap.neg_apply, hl, Int.cast_neg]
    · have := coroot'_nonneg_of_mem_posRoots P.flip b.flip hv (i := i) (by simpa using hi)
      rwa [flip_coroot', hl, Int.cast_nonneg_iff] at this
  have hpos (i : ι) (hi : b.IsPos i) :
      n x i - n u⁻¹ i - m i ≤ 0 ∧ n u⁻¹ i - n y⁻¹ i - k i ≤ 0 := by
    have hm0 := (hdom hm hμ i).2 hi
    have hk0 := (hdom hk hr i).2 hi
    have hxi : m i = 0 → ¬ b.IsPos (P.weylGroupToPerm x i) := fun h ↦ hx i hi (by simp [hm, h])
    have hyi : k i = 0 → b.IsPos (P.weylGroupToPerm y⁻¹ i) := fun h ↦
      not_not.mp fun h' ↦ hy i ((mem_inversions P b _ i).mpr ⟨hi, h'⟩) (by simp [hk, h])
    simp only [n]
    constructor <;> split_ifs <;> grind
  by_cases hi : b.IsPos i
  · have := hpos i hi
    omega
  · have := hpos (-i) ((IsPos.neg_iff_not b i).mpr hi)
    rw [hneg, hneg, hneg, (hdom hm hμ i).1, (hdom hk hr i).1] at this
    omega

/-- **Length is additive in `x t_{μ + r} y = (x t_μ u) (u⁻¹ t_r y)`**, for `x`, `y` and `u` in the
finite Weyl group and dominant `μ` and `r`, if `x` makes every positive root orthogonal to `μ`
negative and `r` is orthogonal to no inversion of `y⁻¹`. The element `u` is arbitrary. The two
conditions hold in particular when `μ` and `r` are regular. -/
theorem extendedAffineLength_mul_of_eq_mul {f₁ f₂ : P.extendedAffineWeylGroup}
    {x u y : P.weylGroup} {μ r : N}
    (hf₁ : (f₁ : N ≃ᵃ[R] N) = P.coweightAffineHom x * AffineEquiv.constVAdd R N μ *
      P.coweightAffineHom u)
    (hf₂ : (f₂ : N ≃ᵃ[R] N) = (P.coweightAffineHom u)⁻¹ *
      AffineEquiv.constVAdd R N r * P.coweightAffineHom y)
    (hμ : μ ∈ dominantChamber P.flip b.flip) (hr : r ∈ dominantChamber P.flip b.flip)
    (hx : ∀ i, b.IsPos i → P.root' i μ = 0 → ¬ b.IsPos (P.weylGroupToPerm x i))
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i r ≠ 0) :
    b.extendedAffineLength (f₁ * f₂) = b.extendedAffineLength f₁ + b.extendedAffineLength f₂ := by
  classical
  have := Fintype.ofFinite ι
  have hf₂' : (f₂ : N ≃ᵃ[R] N) = P.coweightAffineHom (u⁻¹ : P.weylGroup) *
      AffineEquiv.constVAdd R N r * P.coweightAffineHom y := by rw [hf₂]; simp
  have hf : ((f₁ * f₂ : P.extendedAffineWeylGroup) : N ≃ᵃ[R] N) = P.coweightAffineHom x *
      AffineEquiv.constVAdd R N (μ + r) * P.coweightAffineHom y := by
    rw [Subgroup.coe_mul, hf₁, hf₂, AffineEquiv.constVAdd_add]
    simp only [mul_assoc, mul_inv_cancel_left, ← AffineEquiv.mul_def]
  have mem_of_eq {f : P.extendedAffineWeylGroup} {x y : P.weylGroup} {v : N}
      (hf : (f : N ≃ᵃ[R] N) = P.coweightAffineHom x * AffineEquiv.constVAdd R N v *
        P.coweightAffineHom y) : v ∈ P.coweightLattice :=
    coweightAffineHom_mul_constVAdd_mul_mem_extendedAffineWeylGroup_iff.mp (hf ▸ f.property)
  choose m hm using P.mem_coweightLattice.mp (mem_of_eq hf₁)
  choose k hk using P.mem_coweightLattice.mp (mem_of_eq hf₂')
  rw [b.extendedAffineLength_eq_sum_toNat_of_eq_mul hf (m := m + k) (by simp [hm, hk]),
    b.extendedAffineLength_eq_sum_toNat_of_eq_mul hf₁ hm,
    b.extendedAffineLength_eq_sum_toNat_of_eq_mul hf₂' hk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    b.toNat_sub_sub_add_eq_of_mem_dominantChamber hm hk hμ hr hx hy i

/-- The identity has length zero. -/
@[simp]
theorem extendedAffineLength_one : b.extendedAffineLength 1 = 0 :=
  (b.extendedAffineLength_eq_zero_iff 1).mpr (one_mem _)

/-- An alcove stabilizer has length zero. -/
@[simp]
theorem extendedAffineLength_inclusion_fundamentalAlcoveStabilizer
    (ω : P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineLength (Subgroup.inclusion
      (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω) = 0 :=
  (b.extendedAffineLength_eq_zero_iff _).mpr ω.property

/-- Inversion preserves extended affine length. -/
@[simp]
theorem extendedAffineLength_inv (f : P.extendedAffineWeylGroup) :
    b.extendedAffineLength f⁻¹ = b.extendedAffineLength f := by
  rw [extendedAffineLength, map_inv, SemidirectProduct.inv_left]
  exact (b.affineWeylCoxeterSystem_length_conj
    ((P.extendedAffineWeylGroupMulEquiv b).symm f).right⁻¹
    ((P.extendedAffineWeylGroupMulEquiv b).symm f).left⁻¹).trans
      (b.affineWeylCoxeterSystem.length_inv _)

/-- Right multiplication by an alcove stabilizer preserves extended affine length. -/
@[simp]
theorem extendedAffineLength_mul_inclusion_fundamentalAlcoveStabilizer
    (f : P.extendedAffineWeylGroup)
    (ω : P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineLength (f * Subgroup.inclusion
      (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω) =
      b.extendedAffineLength f := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  rw [inclusion_fundamentalAlcoveStabilizer_eq_mulEquiv_inr b, ← map_mul,
    extendedAffineLength_mulEquiv, extendedAffineLength_mulEquiv]
  simp

/-- Left multiplication by an alcove stabilizer preserves extended affine length. -/
@[simp]
theorem extendedAffineLength_inclusion_fundamentalAlcoveStabilizer_mul
    (f : P.extendedAffineWeylGroup)
    (ω : P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineLength (Subgroup.inclusion
      (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω * f) =
      b.extendedAffineLength f := by
  rw [← extendedAffineLength_inv, mul_inv_rev, ← map_inv,
    extendedAffineLength_mul_inclusion_fundamentalAlcoveStabilizer, extendedAffineLength_inv]

/-- Conjugation by a length-zero element preserves extended affine length. -/
theorem extendedAffineLength_inclusion_fundamentalAlcoveStabilizer_conj
    (f : P.extendedAffineWeylGroup)
    (ω : P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineLength (Subgroup.inclusion
        (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω * f *
      (Subgroup.inclusion (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹) =
      b.extendedAffineLength f := by
  rw [← map_inv, extendedAffineLength_mul_inclusion_fundamentalAlcoveStabilizer,
    extendedAffineLength_inclusion_fundamentalAlcoveStabilizer_mul]

/-- The length is subadditive. -/
theorem extendedAffineLength_mul_le (f g : P.extendedAffineWeylGroup) :
    b.extendedAffineLength (f * g) ≤ b.extendedAffineLength f + b.extendedAffineLength g := by
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  obtain ⟨y, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective g
  rw [← map_mul]
  simp only [extendedAffineLength_mulEquiv, SemidirectProduct.mul_left, MonoidHom.comp_apply]
  refine (b.affineWeylCoxeterSystem.length_mul_le _ _).trans_eq ?_
  rw [affineWeylCoxeterSystem_length_conj]

/-- **Conjugation by a based automorphism preserves the length**, since it preserves the
fundamental alcove and the number of affine root hyperplanes separating two points. -/
@[simp]
theorem extendedAffineLength_conjExtendedAffineWeylGroup {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    (f : P.extendedAffineWeylGroup) :
    b.extendedAffineLength (P.conjExtendedAffineWeylGroup δ f) = b.extendedAffineLength f := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  have hδx : P.coweightAffineHom δ x ∈ fundamentalAlcove P b :=
    image_coweightAffineHom_fundamentalAlcove hδ ▸ mem_image_of_mem _ hx
  rw [b.extendedAffineLength_eq_ncard _ hδx, b.extendedAffineLength_eq_ncard f hx,
    coweightAffineHom_apply, conjExtendedAffineWeylGroup_apply_coweightEquiv_symm]
  simpa using P.ncard_separatingAffineRoots_coweightAffineHom δ x (f.val x)

/-- The affine simple reflections, the reflections in the walls of the fundamental alcove, as
elements of the extended affine Weyl group. -/
noncomputable def extendedAffineSimple (k : Option b.support) : P.extendedAffineWeylGroup :=
  Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
    (b.affineWeylCoxeterSystem.simple k)

omit [Archimedean R] in
/-- The affine simple reflections of the extended affine Weyl group are the images of the simple
generators of the Coxeter system of the affine Weyl group. -/
theorem extendedAffineSimple_def (k : Option b.support) :
    b.extendedAffineSimple k =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.affineWeylCoxeterSystem.simple k) :=
  (rfl)

omit [Archimedean R] in
/-- The element `RootPairing.Base.extendedAffineSimple` acts as the reflection in a wall of the
fundamental alcove. -/
@[simp]
theorem coe_extendedAffineSimple (k : Option b.support) :
    (b.extendedAffineSimple k : N ≃ᵃ[R] N) = b.affineSimpleReflection k := by
  rw [extendedAffineSimple_def, Subgroup.coe_inclusion, coe_affineWeylCoxeterSystem_simple]

omit [Archimedean R] in
/-- An affine simple reflection is its own inverse. -/
@[simp]
theorem inv_extendedAffineSimple (k : Option b.support) :
    (b.extendedAffineSimple k)⁻¹ = b.extendedAffineSimple k := by
  rw [extendedAffineSimple_def, ← map_inv, CoxeterSystem.inv_simple]

omit [Archimedean R] in
/-- An affine simple reflection squares to the identity. -/
@[simp]
theorem extendedAffineSimple_mul_self (k : Option b.support) :
    b.extendedAffineSimple k * b.extendedAffineSimple k = 1 :=
  mul_eq_one_iff_eq_inv.mpr (b.inv_extendedAffineSimple k).symm

/-- Multiplication by an affine simple reflection on the left acts on the affine factor. -/
@[simp]
theorem extendedAffineSimple_mul_mulEquiv (k : Option b.support)
    (x : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion (fundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b))]
      P.fundamentalAlcoveStabilizer b) :
    b.extendedAffineSimple k * P.extendedAffineWeylGroupMulEquiv b x =
      P.extendedAffineWeylGroupMulEquiv b
        ⟨b.affineWeylCoxeterSystem.simple k * x.left, x.right⟩ := by
  rw [extendedAffineSimple_def, inclusion_affineWeylGroup_eq_mulEquiv_inl b, ← map_mul]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- Multiplication by the affine simple reflection at `k` on the right acts on the affine factor `w`
of `w ω` as the affine simple reflection `ω sₖ ω⁻¹`, which depends only on `ω` and `k`. -/
theorem exists_mulEquiv_mul_extendedAffineSimple_eq (ω : P.fundamentalAlcoveStabilizer b)
    (k : Option b.support) :
    ∃ l, ∀ w : P.affineWeylGroup,
      P.extendedAffineWeylGroupMulEquiv b ⟨w, ω⟩ * b.extendedAffineSimple k =
        P.extendedAffineWeylGroupMulEquiv b ⟨w * b.affineWeylCoxeterSystem.simple l, ω⟩ := by
  obtain ⟨l, hl⟩ := (b.image_conj_range_affineWeylCoxeterSystem_simple ω).subset
    (mem_image_of_mem _ (mem_range_self k))
  refine ⟨l, fun w ↦ ?_⟩
  rw [extendedAffineSimple_def, inclusion_affineWeylGroup_eq_mulEquiv_inl b, ← map_mul, hl]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

omit [Archimedean R] in
/-- Multiplying twice on the left by an affine simple reflection changes nothing. -/
@[simp]
theorem extendedAffineSimple_mul_extendedAffineSimple_cancel_left (k : Option b.support)
    (f : P.extendedAffineWeylGroup) :
    b.extendedAffineSimple k * (b.extendedAffineSimple k * f) = f := by
  rw [← mul_assoc, extendedAffineSimple_mul_self, one_mul]

omit [Archimedean R] in
/-- Multiplying twice on the right by an affine simple reflection changes nothing. -/
@[simp]
theorem extendedAffineSimple_mul_extendedAffineSimple_cancel_right (k : Option b.support)
    (f : P.extendedAffineWeylGroup) :
    f * b.extendedAffineSimple k * b.extendedAffineSimple k = f := by
  rw [mul_assoc, extendedAffineSimple_mul_self, mul_one]

omit [Archimedean R] in
/-- **Conjugation by a based automorphism `δ` permutes the affine simple reflections** as `δ`
permutes the affine nodes: it fixes the reflection at the affine node `none` and carries the
reflection in the simple root `αᵢ` to the one in `α_{δ i}`. -/
@[simp]
theorem conjExtendedAffineWeylGroup_extendedAffineSimple {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    (k : Option b.support) :
    P.conjExtendedAffineWeylGroup δ (b.extendedAffineSimple k) =
      b.extendedAffineSimple (k.map (b.basedAutSupportPerm ⟨δ, hδ⟩)) := by
  refine Subtype.ext ?_
  rcases k with _ | i
  · simp [b.indexEquiv_highestRoot δ (mem_basedAut_iff_forall_mem_support.mp hδ)]
  · simp [← affineCoreflection_zero]

omit [Archimedean R] in
/-- An element `f` of the extended affine Weyl group which carries the affine simple root `aₗ` to
`aₖ` conjugates the affine simple reflection at `k` to the one at `l`. -/
theorem mul_extendedAffineSimple_mul_inv_eq {f : P.extendedAffineWeylGroup} {k l : Option b.support}
    (h : ∀ x, b.affineSimpleRoot l ((f : N ≃ᵃ[R] N) x) = b.affineSimpleRoot k x) :
    f * b.extendedAffineSimple k * f⁻¹ = b.extendedAffineSimple l := by
  refine Subtype.ext ?_
  simpa [affineSimpleReflection_eq_affineCoreflection] using
    P.mul_affineCoreflection_mul_inv_eq (P.mem_extendedAffineWeylGroup_iff.mp f.property).1
      (c := -b.affineSimpleRoot k 0) (d := -b.affineSimpleRoot l 0) fun x ↦ by
        simpa only [sub_neg_eq_add, ← affineSimpleRoot_eq_root'_add] using h x

/-- An affine simple reflection has length one. -/
@[simp]
theorem extendedAffineLength_extendedAffineSimple (k : Option b.support) :
    b.extendedAffineLength (b.extendedAffineSimple k) = 1 := by
  rw [extendedAffineSimple_def, extendedAffineLength_inclusion_affineWeylGroup,
    CoxeterSystem.length_simple]

/-- Multiplication by an affine simple reflection on the left changes the length by one. -/
theorem extendedAffineLength_extendedAffineSimple_mul (f : P.extendedAffineWeylGroup)
    (k : Option b.support) :
    b.extendedAffineLength (b.extendedAffineSimple k * f) = b.extendedAffineLength f + 1 ∨
      b.extendedAffineLength (b.extendedAffineSimple k * f) + 1 = b.extendedAffineLength f := by
  rw [extendedAffineSimple_def, extendedAffineLength_inclusion_affineWeylGroup_mul,
    extendedAffineLength_def]
  exact b.affineWeylCoxeterSystem.length_simple_mul _ k

/-- Multiplication by an affine simple reflection on the right changes the length by one. -/
theorem extendedAffineLength_mul_extendedAffineSimple (f : P.extendedAffineWeylGroup)
    (k : Option b.support) :
    b.extendedAffineLength (f * b.extendedAffineSimple k) = b.extendedAffineLength f + 1 ∨
      b.extendedAffineLength (f * b.extendedAffineSimple k) + 1 = b.extendedAffineLength f := by
  rw [← b.extendedAffineLength_inv f, ← b.extendedAffineLength_inv (f * _), mul_inv_rev,
    inv_extendedAffineSimple]
  exact b.extendedAffineLength_extendedAffineSimple_mul f⁻¹ k

/-- The affine simple reflection at `k` lowers the length by multiplication on the left exactly when
`k` is a left descent of the affine factor. -/
theorem isLeftDescent_left_iff (f : P.extendedAffineWeylGroup) (k : Option b.support) :
    b.affineWeylCoxeterSystem.IsLeftDescent ((P.extendedAffineWeylGroupMulEquiv b).symm f).left k ↔
      b.extendedAffineLength (b.extendedAffineSimple k * f) < b.extendedAffineLength f := by
  rw [extendedAffineSimple_def, extendedAffineLength_inclusion_affineWeylGroup_mul,
    extendedAffineLength_def, CoxeterSystem.IsLeftDescent]

/-- The affine simple reflection at `k` raises the length by multiplication on the left exactly when
`k` is not a left descent of the affine factor. -/
theorem not_isLeftDescent_left_iff (f : P.extendedAffineWeylGroup) (k : Option b.support) :
    ¬b.affineWeylCoxeterSystem.IsLeftDescent ((P.extendedAffineWeylGroupMulEquiv b).symm f).left k ↔
      b.extendedAffineLength f < b.extendedAffineLength (b.extendedAffineSimple k * f) := by
  rw [isLeftDescent_left_iff]
  have := b.extendedAffineLength_extendedAffineSimple_mul f k
  omega

/-- **Reflecting in a wall that separates the fundamental alcove `A` from `f(A)` lowers the length
by one.** The wall `aₖ = 0` separates them when `aₖ(f p) < 0` for some point `p` of the closed
alcove. -/
theorem extendedAffineLength_extendedAffineSimple_mul_add_one (f : P.extendedAffineWeylGroup)
    {k : Option b.support} {p : N} (hp : p ∈ closedFundamentalAlcove P b)
    (h : b.affineSimpleRoot k ((f : N ≃ᵃ[R] N) p) < 0) :
    b.extendedAffineLength (b.extendedAffineSimple k * f) + 1 = b.extendedAffineLength f := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  -- The affine root `aₖ ∘ f` is negative at `x`, as no affine root separates `x` from `p`.
  have hfx : b.affineSimpleRoot k ((f : N ≃ᵃ[R] N) x) < 0 := by
    obtain ⟨j, n, hjn⟩ := b.exists_affineSimpleRoot_apply_eq_root'_add
      (P.exists_root'_apply_eq_add_intCast_of_mem_extendedAffineWeylGroup f.property) k
    rw [hjn] at h ⊢
    have hne := root'_ne_intCast_of_mem_fundamentalAlcove hx j (-n)
    have hsep : (j, -n) ∉ P.separatingAffineRoots x p := by
      simp [separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove
        (fundamentalAlcove_subset_closedFundamentalAlcove P b hx) hp]
    push_cast at hne
    simp only [mem_separatingAffineRoots, Int.cast_neg, not_and, not_lt] at hsep
    have := (not_lt.mp fun hlt ↦ (hsep hlt).not_gt (by linarith)).lt_of_ne hne
    linarith
  have hbdd (j : ι) : ∃ n : ℤ, (n : R) < P.root' j ((f : N ≃ᵃ[R] N) x) := exists_int_lt _
  rw [b.extendedAffineLength_eq_ncard _ hx, b.extendedAffineLength_eq_ncard f hx, Subgroup.coe_mul,
    coe_extendedAffineSimple, AffineEquiv.coe_mul, comp_apply,
    ncard_separatingAffineRoots_affineSimpleReflection_add_one_of_affineSimpleRoot_neg b hx hbdd
      hfx]

/-- Only finitely many elements of the extended affine Weyl group have bounded length. -/
theorem finite_setOf_extendedAffineLength_le (n : ℕ) :
    {f : P.extendedAffineWeylGroup | b.extendedAffineLength f ≤ n}.Finite := by
  refine (((b.affineWeylCoxeterSystem.finite_setOf_length_le n).prod
    (finite_univ (α := P.fundamentalAlcoveStabilizer b))).image
      fun x ↦ P.extendedAffineWeylGroupMulEquiv b ⟨x.1, x.2⟩).subset fun f hf ↦ ?_
  obtain ⟨x, rfl⟩ := (P.extendedAffineWeylGroupMulEquiv b).surjective f
  exact ⟨(x.left, x.right), ⟨by simpa using hf, mem_univ _⟩, rfl⟩

section Lattice

variable (Y : Submodule ℤ N) (hQ : P.corootSpan ℤ ≤ Y) (hP : Y ≤ P.coweightLattice)

/-- Length on the affine Weyl group of an intermediate lattice, obtained by restriction from
the extended affine Weyl group. -/
noncomputable def latticeAffineLength (f : P.latticeAffineWeylGroup Y hQ hP) : ℕ :=
  b.extendedAffineLength
    (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) f)

/-- Lattice affine length agrees with extended affine length under the canonical inclusion. -/
theorem latticeAffineLength_eq_extendedAffineLength
    (f : P.latticeAffineWeylGroup Y hQ hP) :
    b.latticeAffineLength Y hQ hP f = b.extendedAffineLength
      (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) f) :=
  (rfl)

/-- The semidirect normal form `wω` has length equal to the Coxeter length of `w`. -/
@[simp]
theorem latticeAffineLength_mulEquiv
    (g : P.affineWeylGroup ⋊[(P.affineWeylGroup.normalizerMonoidHom).comp
      (Subgroup.inclusion
        (latticeFundamentalAlcoveStabilizer_le_normalizer_affineWeylGroup b hQ hP))]
      P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.latticeAffineLength Y hQ hP (P.latticeAffineWeylGroupMulEquiv b Y hQ hP g) =
      b.affineWeylCoxeterSystem.length g.left := by
  rw [latticeAffineLength_eq_extendedAffineLength]
  rw [inclusion_latticeAffineWeylGroupMulEquiv, extendedAffineLength_mulEquiv]

/-- Lattice affine length restricts to Coxeter length on the affine Weyl subgroup. -/
@[simp]
theorem latticeAffineLength_inclusion_affineWeylGroup (w : P.affineWeylGroup) :
    b.latticeAffineLength Y hQ hP
      (Subgroup.inclusion (P.affineWeylGroup_le_latticeAffineWeylGroup hQ hP) w) =
      b.affineWeylCoxeterSystem.length w := by
  rw [latticeAffineLength_eq_extendedAffineLength, inclusion_inclusion_affineWeylGroup,
    extendedAffineLength_inclusion_affineWeylGroup]

/-- The length-zero subgroup for an intermediate lattice is its fundamental alcove stabilizer. -/
@[simp]
theorem latticeAffineLength_eq_zero_iff (f : P.latticeAffineWeylGroup Y hQ hP) :
    b.latticeAffineLength Y hQ hP f = 0 ↔
      (f : N ≃ᵃ[R] N) ∈ P.latticeFundamentalAlcoveStabilizer b Y hQ hP := by
  rw [latticeAffineLength_eq_extendedAffineLength, extendedAffineLength_eq_zero_iff,
    mem_latticeFundamentalAlcoveStabilizer]
  exact (and_iff_left ((P.mem_latticeAffineWeylGroup_iff hQ hP).mp f.property).2).symm

/-- Lattice affine length also counts the affine hyperplanes separating the alcoves. -/
theorem latticeAffineLength_eq_ncard (f : P.latticeAffineWeylGroup Y hQ hP) {x : N}
    (hx : x ∈ fundamentalAlcove P b) :
    b.latticeAffineLength Y hQ hP f =
      (P.separatingAffineRoots x ((f : N ≃ᵃ[R] N) x)).ncard :=
  b.extendedAffineLength_eq_ncard _ hx

/-- Inversion preserves lattice affine length. -/
@[simp]
theorem latticeAffineLength_inv (f : P.latticeAffineWeylGroup Y hQ hP) :
    b.latticeAffineLength Y hQ hP f⁻¹ = b.latticeAffineLength Y hQ hP f := by
  simp [latticeAffineLength_eq_extendedAffineLength]

/-- The identity has lattice affine length zero. -/
@[simp]
theorem latticeAffineLength_one : b.latticeAffineLength Y hQ hP 1 = 0 := by
  simp [latticeAffineLength_eq_extendedAffineLength]

/-- An element of the lattice alcove stabilizer has length zero. -/
@[simp]
theorem latticeAffineLength_inclusion_latticeFundamentalAlcoveStabilizer
    (ω : P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.latticeAffineLength Y hQ hP (Subgroup.inclusion
      (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP) ω) = 0 :=
  (b.latticeAffineLength_eq_zero_iff Y hQ hP _).mpr ω.property

/-- Right multiplication by a lattice alcove stabilizer preserves lattice affine length. -/
@[simp]
theorem latticeAffineLength_mul_inclusion_latticeFundamentalAlcoveStabilizer
    (f : P.latticeAffineWeylGroup Y hQ hP)
    (ω : P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.latticeAffineLength Y hQ hP (f * Subgroup.inclusion
      (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP) ω) =
      b.latticeAffineLength Y hQ hP f := by
  simpa only [latticeAffineLength_eq_extendedAffineLength, map_mul,
    inclusion_inclusion_latticeFundamentalAlcoveStabilizer] using
    b.extendedAffineLength_mul_inclusion_fundamentalAlcoveStabilizer
      (Subgroup.inclusion (P.latticeAffineWeylGroup_le_extendedAffineWeylGroup hQ hP) f)
      (Subgroup.inclusion
        (latticeFundamentalAlcoveStabilizer_le_fundamentalAlcoveStabilizer b hQ hP) ω)

/-- Left multiplication by a lattice alcove stabilizer preserves lattice affine length. -/
@[simp]
theorem latticeAffineLength_inclusion_latticeFundamentalAlcoveStabilizer_mul
    (f : P.latticeAffineWeylGroup Y hQ hP)
    (ω : P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    b.latticeAffineLength Y hQ hP (Subgroup.inclusion
      (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP) ω * f) =
      b.latticeAffineLength Y hQ hP f := by
  rw [← latticeAffineLength_inv, mul_inv_rev, ← map_inv,
    latticeAffineLength_mul_inclusion_latticeFundamentalAlcoveStabilizer, latticeAffineLength_inv]

/-- Conjugation by a lattice alcove stabilizer preserves lattice affine length. -/
theorem latticeAffineLength_inclusion_latticeFundamentalAlcoveStabilizer_conj
    (f : P.latticeAffineWeylGroup Y hQ hP)
    (ω : P.latticeFundamentalAlcoveStabilizer b Y hQ hP) :
    let i := Subgroup.inclusion
      (latticeFundamentalAlcoveStabilizer_le_latticeAffineWeylGroup b hQ hP)
    b.latticeAffineLength Y hQ hP (i ω * f * (i ω)⁻¹) = b.latticeAffineLength Y hQ hP f := by
  intro i
  rw [← map_inv, latticeAffineLength_mul_inclusion_latticeFundamentalAlcoveStabilizer,
    latticeAffineLength_inclusion_latticeFundamentalAlcoveStabilizer_mul]

end Lattice

end Base

end RootPairing
