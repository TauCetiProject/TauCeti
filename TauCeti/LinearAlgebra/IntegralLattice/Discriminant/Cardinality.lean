/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.BilinearForm.Dual.Index
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
public import Mathlib.Data.ZMod.Basic

public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

/-!
# Cardinality of an integral lattice's discriminant group

For a nondegenerate integral lattice `L`, the order of its discriminant group is the absolute
value of any Gram determinant:

```text
#(Lᵛ / L) = |det Gram(L)|.
```

This is the symmetric case of `LinearMap.BilinForm.relIndex_dualSubmodule_eq_natAbs_det`, which
computes the index `[Lᵛ : L]` as a Gram determinant for any nondegenerate rational form.  Given a
carrier basis `b`, the corresponding bilinear dual basis is a basis of `Lᵛ`, while `b` itself
gives a basis of the copy of `L` inside `Lᵛ`; the change-of-basis matrix between them is the Gram
matrix of `b`: the coefficient of `b j` along the dual vector indexed by `i` is `B(b j, b i)`,
which equals `B(b i, b j)` by symmetry.

For a nondegenerate sublattice, the index of its pairing in the dual is its discriminant.
For nested sublattices, the same computation gives the size of the image of a functional
on the dual after restricting the pairing.

## Main results

* `TauCeti.IntegralLattice.natCard_range_integralForm_quotient_comap`: the relative index.
* `TauCeti.IntegralLattice.natCard_range_of_comp_dualMap`: the resulting image size.

* `TauCeti.IntegralLattice.natCard_dual_quotient_range_integralForm_restrict`: the index
  of the restricted pairing
  in the dual of a nondegenerate sublattice equals its discriminant.

* `TauCeti.IntegralLattice.dualCarrierBasis_toMatrix_carrierInDualBasis`: the associated
  change-of-basis matrix is the Gram matrix.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_eq_natAbs_gramDet`: the basis-relative
  cardinality formula.
* `TauCeti.IntegralLattice.natCard_discriminantGroup`: the discriminant-group cardinality is the
  lattice discriminant.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_ofGramMatrix`: the formula for a lattice
  constructed from an integral symmetric matrix.
* `TauCeti.IntegralLattice.inv_smul_mem_carrier_of_forall_dvd`: for `p` prime to `det L`, a vector
  pairing into `pℤ` with all of `L` lies in `p L`.
* `TauCeti.IntegralLattice.exists_isCoprime_integralForm`: for a prime `p` prime to `det L`, a
  vector outside `p L` pairs with some lattice vector coprimely to `p`.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_dvd_pow_finrank` and
  `TauCeti.IntegralLattice.exists_mem_dualCarrier_eq_nsmul`: a discriminant group killed by `n`
  has order dividing `n^r`, `r` the rank, and if the order is `n^r` then `L = nLᵛ`.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

open Classical in
/-- The change-of-basis matrix from the dual basis to the embedded carrier basis is the Gram
matrix. -/
theorem dualCarrierBasis_toMatrix_carrierInDualBasis (L : IntegralLattice V)
    [L.IsNondegenerate] {ι : Type v} [Finite ι]
    (b : Basis ι ℤ L) :
    (L.dualCarrierBasis b).toMatrix
        ((↑) ∘ L.carrierInDualBasis b) = L.gramMatrix b := by
  ext i j
  rw [Basis.toMatrix_apply]
  apply Int.cast_injective (α := ℚ)
  rw [L.intCast_gramMatrix_apply]
  simp only [L.dualCarrierBasis_repr, Function.comp_apply, Basis.dualBasis_repr,
    L.dualPairingEquiv_cast, coe_carrierInDualBasis_apply]
  exact L.isSymm.eq _ _

open Classical in
/-- The discriminant group has cardinality equal to the absolute value of the Gram determinant in
any carrier basis. For a degenerate lattice both sides are `0`: the discriminant group is
infinite, so its cardinality is `0`. -/
theorem natCard_discriminantGroup_eq_natAbs_gramDet (L : IntegralLattice V)
    {ι : Type v} [Fintype ι] (b : Basis ι ℤ L) :
    Nat.card L.DiscriminantGroup = (L.gramDet b).natAbs := by
  by_cases h : L.form.Nondegenerate
  · -- The Gram matrix is the matrix of `integralForm`, whose values cast to those of the form.
    rw [gramDet_def, L.gramMatrix_eq_toMatrix b,
      ← L.form.relIndex_dualSubmodule_eq_natAbs_det h L.carrier L.integralForm
        L.integralForm_cast b,
      ← Submodule.natCard_quotient_submoduleOf, ← carrierInDual_eq_submoduleOf]
    -- `DiscriminantGroup` abbreviates this quotient of `dualCarrier`, the dual submodule; the
    -- quotient by a submodule is the quotient by its additive subgroup.
    rfl
  · have hinf : Infinite L.DiscriminantGroup :=
      not_finite_iff_infinite.mp fun hfin ↦ h (L.finite_discriminantGroup_iff_nondegenerate.mp hfin)
    rw [Nat.card_eq_zero_of_infinite, ← L.discriminant_eq_natAbs_gramDet b,
      (L.discriminant_eq_zero_iff).mpr h]

/-- **The order of the discriminant group is the lattice discriminant.** For a degenerate lattice
both sides are `0`: the discriminant group is infinite, so its cardinality is `0`. -/
theorem natCard_discriminantGroup (L : IntegralLattice V) :
    Nat.card L.DiscriminantGroup = L.discriminant := by
  classical
  rw [L.natCard_discriminantGroup_eq_natAbs_gramDet (Module.Free.chooseBasis ℤ L),
    L.discriminant_eq_natAbs_gramDet (Module.Free.chooseBasis ℤ L)]

/-- **Vectors pairing into `pℤ` are divisible by `p`** when `p` is prime to the discriminant: if
`p` divides the pairing of `v` with every lattice vector, then `v / p` lies in `L`. -/
theorem inv_smul_mem_carrier_of_forall_dvd (L : IntegralLattice V) {p : ℕ}
    [NeZero p] (hp : p.Coprime L.discriminant) {v : L}
    (hv : ∀ w : L, (p : ℤ) ∣ L.integralForm v w) :
    (p : ℚ)⁻¹ • (v : V) ∈ L.carrier := by
  have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  -- The vector `v / p` lies in the dual lattice, and its class in the discriminant group has
  -- order dividing both `p` and the order `|det L|` of that group.
  have hdual : (p : ℚ)⁻¹ • (v : V) ∈ L.dualCarrier := by
    rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨k, hk⟩ := hv ⟨y, hy⟩
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    rw [eq_intCast, map_smul, LinearMap.smul_apply, smul_eq_mul, ← L.integralForm_cast v ⟨y, hy⟩,
      hk]
    push_cast
    field_simp
  set x : L.DiscriminantGroup := Submodule.Quotient.mk ⟨_, hdual⟩
  have hpx : p • x = 0 := by
    rw [← Submodule.Quotient.mk_smul, discriminantGroup_mk_eq_zero_iff,
      Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℚ]
    simpa only [smul_smul, mul_inv_cancel₀ hp₀, one_smul] using v.property
  have horder : addOrderOf x = 1 := Nat.eq_one_of_dvd_coprimes hp
    (addOrderOf_dvd_of_nsmul_eq_zero hpx)
    ((addOrderOf_dvd_natCard x).trans (L.natCard_discriminantGroup).dvd)
  exact (L.discriminantGroup_mk_eq_zero_iff _).mp (AddMonoid.addOrderOf_eq_one_iff.mp horder)

/-- **A vector outside `p L` pairs with some lattice vector coprimely to `p`** when the prime `p`
is prime to the discriminant. -/
theorem exists_isCoprime_integralForm (L : IntegralLattice V) {p : ℕ}
    (hp : p.Prime) (hd : p.Coprime L.discriminant) {v : L} (hv : ∀ y : L, v ≠ (p : ℤ) • y) :
    ∃ w : L, IsCoprime (L.integralForm v w) p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra! h
  have hmem := L.inv_smul_mem_carrier_of_forall_dvd hd fun w ↦ by
    simpa [isCoprime_comm, Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)] using h w
  exact hv ⟨_, hmem⟩ (Subtype.ext (by simp [← Nat.cast_smul_eq_nsmul ℚ, hp.ne_zero]))

open Classical in
/-- The discriminant group of a lattice constructed from an integral symmetric matrix has
cardinality equal to the absolute value of that matrix's determinant; for a singular matrix both
sides are `0`, the discriminant group being infinite. -/
@[simp]
theorem natCard_discriminantGroup_ofGramMatrix {ι : Type v} [Fintype ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    Nat.card (ofGramMatrix b G hG).DiscriminantGroup = G.det.natAbs := by
  rw [natCard_discriminantGroup, discriminant_ofGramMatrix]

/-! ## Discriminant groups killed by `n` -/

section Torsion

variable (L : IntegralLattice V) [L.IsNondegenerate] (n : ℕ)

omit [L.IsNondegenerate] in
/-- A dual vector whose discriminant class is killed by `n` has its `n`-th multiple in the
lattice. -/
theorem nsmul_mem_carrier (hn : ∀ x : L.DiscriminantGroup, n • x = 0)
    (y : L.dualCarrier) : n • (y : V) ∈ L.carrier := by
  have h := hn (L.carrierInDual.mkQ y)
  rwa [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_carrierInDual_iff,
    Submodule.coe_smul_of_tower] at h

omit [L.IsNondegenerate] in
/-- When `nA_L = 0`, the image `nLᵛ` of multiplication by `n` lies in `L`, viewed inside `Lᵛ`. -/
private theorem range_nsmul_le_carrierInDual (hn : ∀ x : L.DiscriminantGroup, n • x = 0) :
    (nsmulAddMonoidHom (α := L.dualCarrier) n).range ≤ L.carrierInDual.toAddSubgroup := by
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_toAddSubgroup, mem_carrierInDual_iff, nsmulAddMonoidHom_apply,
    Submodule.coe_smul_of_tower]
  exact L.nsmul_mem_carrier n hn y

omit [L.IsNondegenerate] in
/-- The index of `L` in `Lᵛ` is the order of the discriminant group. -/
private theorem index_carrierInDual :
    L.carrierInDual.toAddSubgroup.index = Nat.card L.DiscriminantGroup :=
  AddSubgroup.index_eq_card _

/-- The index of `nLᵛ` in `Lᵛ` is `n^r`, `r` the rank. -/
private theorem index_range_nsmul :
    (nsmulAddMonoidHom (α := L.dualCarrier) n).range.index = n ^ finrank ℚ V := by
  rw [AddSubgroup.index_range_nsmul, finrank_dualCarrier]

/-- **A discriminant group killed by `n` has order dividing `n^r`**, `r` the rank: it is a
quotient of `Lᵛ/nLᵛ ≅ (ℤ/n)^r`. -/
theorem natCard_discriminantGroup_dvd_pow_finrank
    (hn : ∀ x : L.DiscriminantGroup, n • x = 0) :
    Nat.card L.DiscriminantGroup ∣ n ^ finrank ℚ V := by
  rw [← L.index_carrierInDual, ← L.index_range_nsmul]
  exact AddSubgroup.index_dvd_of_le (L.range_nsmul_le_carrierInDual n hn)

/-- **If the discriminant group is killed by `n` and has order `n^r`, `r` the rank, then
`L = nLᵛ`**: every lattice vector is `n` times a dual vector. -/
theorem exists_mem_dualCarrier_eq_nsmul (hn : ∀ x : L.DiscriminantGroup, n • x = 0)
    (hcard : Nat.card L.DiscriminantGroup = n ^ finrank ℚ V) {x : V} (hx : x ∈ L.carrier) :
    ∃ y ∈ L.dualCarrier, x = n • y := by
  have hle := L.range_nsmul_le_carrierInDual n hn
  have hrel := AddSubgroup.relIndex_mul_index hle
  rw [L.index_carrierInDual, hcard, ← L.index_range_nsmul] at hrel
  have hK : L.carrierInDual.toAddSubgroup ≤ (nsmulAddMonoidHom (α := L.dualCarrier) n).range :=
    AddSubgroup.relIndex_eq_one.mp
      (Nat.eq_of_mul_eq_mul_right (by rw [L.index_range_nsmul, ← hcard]; exact Nat.card_pos)
        (hrel.trans (one_mul _).symm))
  obtain ⟨y, hy⟩ := hK ((Submodule.mem_toAddSubgroup _).mpr
    ((L.mem_carrierInDual_iff ⟨x, L.le_dualCarrier hx⟩).mpr hx))
  have hy' := congrArg Subtype.val hy
  rw [nsmulAddMonoidHom_apply, Submodule.coe_smul_of_tower] at hy'
  exact ⟨y, y.property, hy'.symm⟩

end Torsion

/-- The discriminant of a nondegenerate restriction is the index of its pairing in the dual. -/
theorem natCard_dual_quotient_range_integralForm_restrict {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) (S : Submodule ℤ E')
    [(E'.restrict S).IsNondegenerate] :
    Nat.card (Module.Dual ℤ S ⧸ LinearMap.range (E'.integralForm.restrict S)) =
      (E'.restrict S).discriminant := by
  let eD : Module.Dual ℤ S ≃ₗ[ℤ] (E'.restrict S).dualCarrier :=
    (LinearEquiv.dualMap (E'.restrictCarrierEquiv S).symm).trans
      (E'.restrict S).dualPairingEquiv.symm
  have heD (f : Module.Dual ℤ S) (t : S) :
      ((E'.restrict S).dualPairingEquiv (eD f) (E'.restrictCarrierEquiv S t) : ℚ) = f t := by
    simp [eD]
  have hmap : (LinearMap.range (E'.integralForm.restrict S)).map eD.toLinearMap =
      (E'.restrict S).carrierInDual := by
    ext z; rw [Submodule.mem_map_equiv, LinearMap.mem_range, (E'.restrict S).mem_carrierInDual_iff]
    constructor
    · rintro ⟨s, hs⟩
      have hz : z = ⟨(E'.restrictCarrierEquiv S s).val,
          (E'.restrict S).le_dualCarrier (E'.restrictCarrierEquiv S s).property⟩ :=
        (E'.restrict S).dualPairingEquiv.injective <| LinearMap.ext fun y ↦ by
          obtain ⟨t, rfl⟩ := (E'.restrictCarrierEquiv S).surjective y
          apply Int.cast_injective (α := ℚ)
          rw [← LinearEquiv.apply_symm_apply eD z, heD, ← hs,
            (E'.restrict S).dualPairingEquiv_cast, ← (E'.restrict S).integralForm_cast,
            integralForm_restrictCarrierEquiv]
          rfl
      rw [hz]; exact (E'.restrictCarrierEquiv S s).property
    · intro hz
      obtain ⟨s, hs⟩ := (E'.restrictCarrierEquiv S).surjective ⟨z.val, hz⟩
      refine ⟨s, LinearMap.ext fun t ↦ Int.cast_injective (α := ℚ) ?_⟩
      have hcast := (E'.restrict S).dualPairingEquiv_cast z (E'.restrictCarrierEquiv S t)
      have hlhs : ((E'.restrict S).dualPairingEquiv z (E'.restrictCarrierEquiv S t) : ℚ) =
          ((eD.symm z) t : ℚ) := by rw [← heD (eD.symm z) t, LinearEquiv.apply_symm_apply]
      rw [hlhs] at hcast
      rw [hcast, ← congrArg Subtype.val hs, ← (E'.restrict S).integralForm_cast,
        integralForm_restrictCarrierEquiv]
      rfl
  rw [Nat.card_congr (Submodule.Quotient.equiv _ _ eD hmap).toEquiv,
    (E'.restrict S).natCard_discriminantGroup]

/-- The pairing identifies a sublattice index with the corresponding dual image index. -/
theorem natCard_range_integralForm_quotient_comap {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    [(E'.restrict S).IsNondegenerate] :
    Nat.card (LinearMap.range (E'.integralForm.restrict S) ⧸
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S))) =
      Nat.card (S ⧸ M.submoduleOf S) := by
  let g := (E'.integralForm.restrict S).rangeRestrict
  have hginj : Function.Injective g := fun _ _ hxy ↦
    E'.integralForm_restrict_injective S (congrArg Subtype.val hxy)
  let eg := LinearEquiv.ofBijective g ⟨hginj, LinearMap.surjective_rangeRestrict _⟩
  have hmap : (M.submoduleOf S).map eg.toLinearMap =
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S)) := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxM, hxf⟩ ↦ ⟨⟨x.val, hxM⟩, LinearMap.ext fun y ↦
      LinearMap.congr_fun (congrArg Subtype.val hxf) (Submodule.inclusion hMS y)⟩, ?_⟩
    rintro ⟨⟨u, huM⟩, hu⟩
    obtain ⟨x, hx⟩ := eg.surjective ⟨f, hf⟩
    have hsub : x.val - u ∈ R := hR _ fun m hm ↦ by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val hx) ⟨m, hMS hm⟩
      have h2 := LinearMap.congr_fun hu ⟨m, hm⟩
      rw [map_sub, E'.isSymm_integralForm.eq m x.val, E'.isSymm_integralForm.eq m u]
      exact sub_eq_zero.mpr (h1.trans h2.symm)
    have hxu : x.val = u := sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hsub
      ((E'.integralForm.orthogonal R).sub_mem (hSR x.property) (hSR (hMS huM))))
    exact ⟨x, hxu.symm ▸ huM, hx⟩
  exact (Nat.card_congr (Submodule.Quotient.equiv _ _ eg hmap).toEquiv).symm

/-- The image size of a functional factoring through dual restriction is the product
of the discriminant of the larger lattice and the sublattice index. -/
theorem natCard_range_of_comp_dualMap {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    (hsat : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ M)
    [(E'.restrict S).IsNondegenerate]
    (dw : Module.Dual ℤ M →ₗ[ℤ] ZMod n)
    (hker : LinearMap.ker dw = LinearMap.range (E'.integralForm.restrict M))
    (hres : Function.Surjective (E'.integralForm.compl₂ S.subtype)) :
    Nat.card (LinearMap.range (dw.comp ((Submodule.inclusion hMS).dualMap.comp
      (E'.integralForm.compl₂ S.subtype)))) =
      (E'.restrict S).discriminant * Nat.card (S ⧸ M.submoduleOf S) := by
  -- Compute [Dual M : Q0] via Qsat. The two factors are disc(S) and [S : M].
  let Q0 := (LinearMap.range (E'.integralForm.restrict M)).comap
    (Submodule.inclusion hMS).dualMap
  let Qsat := LinearMap.range (E'.integralForm.restrict S)
  have hQ0_le : Q0 ≤ Qsat := by
    intro f hf
    obtain ⟨⟨u, huM⟩, hu⟩ := hf
    refine ⟨⟨u, hMS huM⟩, LinearMap.ext fun s ↦ ?_⟩
    obtain ⟨k, hk, hks⟩ := hsat s.val s.property
    have h1 := LinearMap.congr_fun hu ⟨k • s.val, hks⟩
    have h2 : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) = k * f s := by
      have hLHS : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) =
          E'.integralForm.restrict M ⟨u, huM⟩ ⟨k • s.val, hks⟩ := by
        rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          map_zsmul, smul_eq_mul]
      have hRHS : f (Submodule.inclusion hMS ⟨k • s.val, hks⟩) = k * f s := by
        have hsub : Submodule.inclusion hMS ⟨k • s.val, hks⟩ = k • s := Subtype.ext rfl
        rw [hsub, map_zsmul, smul_eq_mul]
      exact hLHS.trans (h1.trans hRHS)
    exact mul_left_cancel₀ hk h2
  have hreq : LinearMap.range (dw.comp (Submodule.inclusion hMS).dualMap) =
      LinearMap.range (dw.comp ((Submodule.inclusion hMS).dualMap.comp
        (E'.integralForm.compl₂ S.subtype))) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hres, Submodule.map_top]
  have h := (dw.comp (Submodule.inclusion hMS).dualMap).quotKerEquivRange
  rw [LinearMap.ker_comp, hker] at h
  have hidx : Q0.toAddSubgroup.relIndex Qsat.toAddSubgroup * Qsat.toAddSubgroup.index =
      Q0.toAddSubgroup.index :=
    AddSubgroup.relIndex_mul_index hQ0_le
  rw [← hreq, ← Nat.card_congr h.toEquiv]
  refine hidx.symm.trans ?_
  rw [mul_comm, AddSubgroup.index, AddSubgroup.relIndex]
  exact congrArg₂ (· * ·)
    (natCard_dual_quotient_range_integralForm_restrict E' S)
    (natCard_range_integralForm_quotient_comap E' hMS hSR hdisj hR)

end TauCeti.IntegralLattice
