/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.RootCurve
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct
import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.Pi
import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Cartan directions in curve spans of the loop Grassmannian

Let `G` be an affine group of finite type over a commutative ring `k`, with a split maximal torus
`T` and a root datum `P` on the character lattice of `T` with a chosen base. Let `H_i ∈ Lie G` be
the coroot vectors (`TauCeti.SplitMaximalTorus.corootVector`). For a coweight `μ` and a
coweight `y` in its saturated set, let `k_{-α_i}` be the string length of `y` in the direction
`-α_i`, the largest `n` such that `y + n α_i^∨` lies in the saturated set of `μ`. This file studies
the `k`-submodule `C^cur_{y,μ}` of `Lie(G)(k⸨t⸩)` spanned by the vectors `t⁻ⁿ H_i`, for the simple
roots `α_i` and `1 ≤ n ≤ k_{-α_i}`.

Suppose that `T` has a system of root groups, and let `y` be a dominant coweight. Let `Z` be a
subfunctor of the loop Grassmannian `Gr_G` which is stable under the root groups of the
negatives of the simple roots, regarded as groups of constant loops, and which contains the affine
root curves through `t^y` for the simple roots and their negatives, with exponents up to the string
lengths. Then `C^cur_{y,μ}` lies in the span of the derivatives of formal curves in `Z` through
`t^y`. In particular this holds for the subfunctor `Gr_{≤μ}`
(`TauCeti.SplitMaximalTorus.schubertSubfunctor`), which is defined by its points over fields and can
have more points over nonreduced algebras than the closure of the orbit of `t^μ`. For this
closure, see the file `SchubertVariety/CartanDirection.lean`. No assumption on the characteristic is
needed.

For a finite product of groups with the product torus, `C^cur_{y,μ}` is the direct sum of the
submodules of the factors, if `y` lies in the saturated set of `μ`. Otherwise it can be zero while
the submodule of a factor is not.

## Main definitions

* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan`: the submodule `C^cur_{y,μ}`.

## Main results

* `TauCeti.SplitMaximalTorus.mem_cartanCurveTangentSpan_iff`: a vector lies in `C^cur_{y,μ}`
  exactly when, for every `m`, its coefficient of `tᵐ` lies in the span of the `H_i` for the simple
  roots `α_i` with `1 ≤ -m ≤ k_{-α_i}`. In particular there is no term with exponent `0`.
* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_le_tangentTensor` and
  `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_le_adTangentValuedIn`: the torus `T` acts
  trivially on `C^cur_{y,μ}`, and `C^cur_{y,μ}` is contained in
  `Ad(t^y) Lie(G)(t⁻¹k[t⁻¹])`, the tangent space of `Gr_G` at `t^y`.
* `cartanCurveTangentSpan_sup_tangentTensor_inf_tangentTensor_principalPartSubmodule`, in the
  namespace `TauCeti.SplitMaximalTorus`: the part of `C^cur_{y,μ} + k⟦t⟧ ⊗ 𝔤_1` in
  `t⁻¹k[t⁻¹] ⊗ 𝔤_1` is `C^cur_{y,μ}`, for the weight space `𝔤_1` of weight `1`.
* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_self`: `C^cur_{μ,μ} = 0`.
* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_eq_bot_of_notMem_saturatedSet`: if `y` is
  dominant, then `C^cur_{y,μ} = 0` unless `y` lies in the saturated set of `μ`.
* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_zsmul_coroot`: the submodule in rank one.
* `TauCeti.SplitMaximalTorus.cartanCurveTangentSpan_pi` and
  `TauCeti.SplitMaximalTorus.mem_cartanCurveTangentSpan_pi_iff`: for a product of groups,
  `C^cur_{y,μ}` is the direct sum of the submodules of the factors.
* `TauCeti.SplitMaximalTorus.RootGroups.cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan`:
  the inclusion of `C^cur_{y,μ}` in the curve span of a subfunctor `Z` as above. The case of
  `Gr_{≤μ}` is `cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan_schubertSubfunctor`, in
  the same namespace.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.3.1 and (4.3.6). They work over an
  algebraically closed field of positive characteristic and with the closure of the orbit of `t^μ`.
-/

public section

open CategoryTheory Opposite WithConv RootPairing TauCeti.Cocharacter TauCeti.FunctorOfPoints
  TauCeti.HopfAlgebra
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable (T : SplitMaximalTorus k H r) {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (b : P.Base) (μ y : Y)

/-- **The Cartan directions `C^cur_{y,μ}` from affine root curves**: the `k`-submodule of
`Lie(G)(k⸨t⸩)` spanned by the vectors `t⁻ⁿ H_i`, for the simple roots `α_i` and for
`1 ≤ n ≤ k_{-α_i}`, where `H_i` is the coroot vector and `k_{-α_i}` is the string length of `y` in
the direction `-α_i` inside the saturated set of `μ`. -/
noncomputable def cartanCurveTangentSpan : Submodule k (Derivation k H
    (Bialgebra.CounitAlgebra k H k⸨X⸩)) :=
  Submodule.span k {x | ∃ i ∈ b.support, ∃ n : ℕ, 1 ≤ n ∧
    n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i) ∧
      x = (HahnSeries.single (-n : ℤ) 1 : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i)}

variable {T b μ y}

/-- A submodule contains `C^cur_{y,μ}` exactly when it contains the generators `t⁻ⁿ H_i`. -/
theorem cartanCurveTangentSpan_le_iff
    {W : Submodule k (Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩))} :
    T.cartanCurveTangentSpan b μ y ≤ W ↔ ∀ i ∈ b.support, ∀ n : ℕ, 1 ≤ n →
      n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i) →
        (HahnSeries.single (-n : ℤ) 1 : k⸨X⸩) •
          Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈ W := by
  rw [cartanCurveTangentSpan, Submodule.span_le]
  exact ⟨fun h i hi n hn hn' ↦ h ⟨i, hi, n, hn, hn', rfl⟩,
    fun h _ ⟨i, hi, n, hn, hn', hx⟩ ↦ hx ▸ h i hi n hn hn'⟩

/-- The submodule `C^cur_{y,μ}` contains `a t⁻ⁿ H_i` for the simple roots `α_i`, for
`1 ≤ n ≤ k_{-α_i}` and `a ∈ k`. -/
theorem single_neg_smul_corootVector_mem_cartanCurveTangentSpan {i : ι} (hi : i ∈ b.support) {n : ℕ}
    (hn : 1 ≤ n) (hn' : n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i))
    (a : k) :
    (HahnSeries.single (-n : ℤ) a : k⸨X⸩) •
      Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
        T.cartanCurveTangentSpan b μ y := by
  have h := Submodule.smul_mem _ a
    ((cartanCurveTangentSpan_le_iff (T := T) (y := y)).mp le_rfl i hi n hn hn')
  rwa [← smul_assoc, ← hahnSeries_single_smul, smul_eq_mul, mul_one] at h

/-- The submodule `C^cur_{y,μ}` increases with `μ`. -/
theorem cartanCurveTangentSpan_mono {ν : Y} (h : P.flip.rootLE b.flip μ ν) :
    T.cartanCurveTangentSpan b μ y ≤ T.cartanCurveTangentSpan b ν y :=
  cartanCurveTangentSpan_le_iff.mpr fun _ hi _ hn hn' ↦
    single_neg_smul_corootVector_mem_cartanCurveTangentSpan hi hn
      (hn'.trans (saturatedStringLength_mono h)) (1 : k)

/-- **The coefficients of the vectors in `C^cur_{y,μ}`.** A vector `x` in `Lie(G)(k⸨t⸩)` belongs to
`C^cur_{y,μ}` exactly when, for every integer `m`, its coefficient of `tᵐ` lies in the span of the
`H_i` for the simple roots `α_i` with `m < 0` and `-m ≤ k_{-α_i}`. -/
theorem mem_cartanCurveTangentSpan_iff {x : Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)} :
    x ∈ T.cartanCurveTangentSpan b μ y ↔ ∀ m : ℤ,
      Derivation.mapValueLinear (HahnSeries.coeff.linearMap m) x ∈
        Submodule.span k (T.corootVector P '' {i | i ∈ b.support ∧ m < 0 ∧
          -m ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)}) := by
  refine ⟨fun hx m ↦ ?_, fun hx ↦ ?_⟩
  · refine (cartanCurveTangentSpan_le_iff (W := (Submodule.span k _).comap
      (Derivation.mapValueLinear (HahnSeries.coeff.linearMap m)))).mpr (fun i hi n hn hn' ↦ ?_) hx
    rw [Submodule.mem_comap, ← IsScalarTower.toAlgHom_eq_ofId,
      Derivation.mapValueLinear_coeff_single_one_smul_mapValue_toAlgHom]
    split_ifs with h
    · exact Submodule.subset_span ⟨i, ⟨hi, by omega, by omega⟩, rfl⟩
    · exact zero_mem _
  · -- Only finitely many coefficients are nonzero.
    let N := b.support.sup fun i ↦
      P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)
    rw [← Derivation.sum_single_smul_mapValue_toAlgHom_mapValueLinear_coeff (x := x)
      (s := Finset.Ico (-N : ℤ) 0) fun m hm ↦ ?_]
    · refine sum_mem fun m _ ↦ ?_
      generalize Derivation.mapValueLinear (HahnSeries.coeff.linearMap m) x = d, hx m = hd
      induction hd using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨i, ⟨hi, hm, hm'⟩, rfl⟩ := hd
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨m.natAbs, by omega⟩
        rw [IsScalarTower.toAlgHom_eq_ofId]
        exact single_neg_smul_corootVector_mem_cartanCurveTangentSpan hi (by omega) (by omega) 1
      | zero => rw [map_zero, smul_zero]; exact zero_mem _
      | add d d' _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
      | smul c d _ h => rw [map_smul, smul_comm]; exact Submodule.smul_mem _ c h
    · have h := hx m
      rw [show {i | i ∈ b.support ∧ m < 0 ∧
          -m ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)} = ∅ from
            Set.eq_empty_of_forall_notMem fun i hi ↦ ?_,
        Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h
      · exact h
      · obtain ⟨hi, hm0, hm'⟩ := hi
        rw [Finset.mem_Ico] at hm
        have := Finset.le_sup (f := fun i ↦
          P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)) hi
        omega

/-- **The torus acts trivially on `C^cur_{y,μ}`**: it is contained in `t⁻¹k[t⁻¹] ⊗ 𝔤₁`, for the
weight space `𝔤₁` of weight `1` of the adjoint action of `T`, if the cotangent space of `G` at the
identity is projective. -/
theorem cartanCurveTangentSpan_le_tangentTensor
    [Module.Projective k (Bialgebra.CotangentSpace k H)] :
    T.cartanCurveTangentSpan b μ y ≤
      Bialgebra.tangentTensor (LaurentSeries.principalPartSubmodule k k 0)
        (Derivation.adjointWeightSpace T.coordinateMap.hom 1) := by
  refine cartanCurveTangentSpan_le_iff.mpr fun i _ n hn _ ↦ ?_
  have h := Bialgebra.tangentScalarExtensionEquiv_tmul_mem_tangentTensor
    (LaurentSeries.single_mem_principalPartSubmodule_iff (R := k) (a := 0) (n := (-n : ℤ))
      (v := (1 : k)) |>.mpr (.inr (by omega)))
    (T.cotangentLinearEquiv_symm_corootVector_mem_adjointWeightSpace_one P i)
  rwa [Derivation.tangentScalarExtensionEquiv_tmul, LinearEquiv.apply_symm_apply] at h

/-- `C^cur_{y,μ}` is contained in `Ad(t^y) Lie(G)(t⁻¹k[t⁻¹])`, the tangent space of `Gr_G` at
`t^y`. -/
theorem cartanCurveTangentSpan_le_adTangentValuedIn :
    T.cartanCurveTangentSpan b μ y ≤ Bialgebra.adTangentValuedIn (loopPoint k (T.cocharacter P y))
      (LaurentSeries.principalPartSubmodule k k 0) := by
  refine cartanCurveTangentSpan_le_iff.mpr fun i _ n hn _ ↦ ?_
  exact T.smul_mapValue_corootVector_mem_adTangentValuedIn P y i <|
    LaurentSeries.single_mem_principalPartSubmodule_iff.mpr (.inr (by omega))

/-- The part of `C^cur_{y,μ} + k⟦t⟧ ⊗ 𝔤_1` in `t⁻¹k[t⁻¹] ⊗ 𝔤_1` is `C^cur_{y,μ}`. -/
theorem cartanCurveTangentSpan_sup_tangentTensor_inf_tangentTensor_principalPartSubmodule
    [Module.Projective k (Bialgebra.CotangentSpace k H)] :
    (T.cartanCurveTangentSpan b μ y ⊔ Bialgebra.tangentTensor (LaurentSeries.lattice k k 0)
        (Derivation.adjointWeightSpace T.coordinateMap.hom 1)) ⊓
      Bialgebra.tangentTensor (LaurentSeries.principalPartSubmodule k k 0)
        (Derivation.adjointWeightSpace T.coordinateMap.hom 1) =
          T.cartanCurveTangentSpan b μ y := by
  have hle (V : Submodule k k⸨X⸩) :
      Bialgebra.tangentTensor V (Derivation.adjointWeightSpace T.coordinateMap.hom 1) ≤
        Bialgebra.tangentValuedIn k H V :=
    (Bialgebra.tangentTensor_mono le_rfl le_top).trans_eq (Bialgebra.tangentTensor_top V)
  have h := eq_bot_mono (inf_le_inf (hle _) (hle _)) (Bialgebra.isCompl_tangentValuedIn
    (LaurentSeries.isCompl_lattice_principalPartSubmodule (R := k) (V := k) 0)).inf_eq_bot
  rw [sup_inf_assoc_of_le _ cartanCurveTangentSpan_le_tangentTensor, h, sup_bot_eq]

/-- For `y = μ` there are no Cartan directions. -/
@[simp]
theorem cartanCurveTangentSpan_self : T.cartanCurveTangentSpan b μ μ = ⊥ := by
  refine eq_bot_iff.mpr (cartanCurveTangentSpan_le_iff.mpr fun i hi n hn hn' ↦ ?_)
  have hneg : P.reflectionPerm i i ∈ negRoots P.flip b.flip := by
    rw [← flip_reflectionPerm, reflectionPerm_self_mem_negRoots_iff_mem_posRoots]
    exact support_subset_posRoots P.flip b.flip (by rwa [Base.flip_support])
  rw [saturatedStringLength_self_of_mem_negRoots hneg] at hn'
  omega

/-- If `y` is dominant and does not lie in the saturated set of `μ`, then there are no Cartan
directions. -/
theorem cartanCurveTangentSpan_eq_bot_of_notMem_saturatedSet
    (hy : y ∈ dominantChamber P.flip b.flip) (h : y ∉ P.flip.saturatedSet b.flip μ) :
    T.cartanCurveTangentSpan b μ y = ⊥ := by
  refine eq_bot_iff.mpr (cartanCurveTangentSpan_le_iff.mpr fun i hi n hn hn' ↦ absurd ?_ h)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ((mem_dominantChamber_flip_iff P b y).mp hy i hi)
  exact mem_saturatedSet_of_saturatedStringLength_ne_zero (i := P.reflectionPerm i i) (m := m)
    (by simpa using hm) (by omega)

/-- **The Cartan directions in rank one.** If `α_i` is the only simple root and `0 ≤ m`, then for
`μ = m α_i^∨` and `y = l α_i^∨` the submodule `C^cur_{y,μ}` is the span of the vectors `t⁻ⁿ H_i`
with `1 ≤ n ≤ m - l`. For instance, it is spanned by `t⁻¹ H_i` for `(l, m) = (0, 1)` and for
`(l, m) = (1, 2)`. -/
theorem cartanCurveTangentSpan_zsmul_coroot {i : ι} (hb : b.support = {i}) (l : ℤ) {m : ℤ}
    (hm : 0 ≤ m) :
    T.cartanCurveTangentSpan b (m • P.coroot i) (l • P.coroot i) =
      Submodule.span k ((fun n : ℕ ↦ (HahnSeries.single (-n : ℤ) 1 : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i)) ''
          {n | 1 ≤ n ∧ (n : ℤ) ≤ m - l}) := by
  have hk {n : ℕ} (hn : 1 ≤ n) : n ≤ P.flip.saturatedStringLength b.flip (m • P.coroot i)
      (l • P.coroot i) (P.reflectionPerm i i) ↔ (n : ℤ) ≤ m - l := by
    have h : P.flip.saturatedStringLength b.flip (m • P.coroot i) (l • P.coroot i)
        (P.reflectionPerm i i) = (m - l).toNat := by
      simpa only [flip_root, flip_reflectionPerm] using
        saturatedStringLength_zsmul_root_reflectionPerm_self (b := b.flip)
          (by rwa [Base.flip_support]) l hm
    omega
  refine le_antisymm (cartanCurveTangentSpan_le_iff.mpr fun j hj n hn hn' ↦ ?_)
    (Submodule.span_le.mpr ?_)
  · obtain rfl : j = i := by simpa [hb] using hj
    exact Submodule.subset_span ⟨n, ⟨hn, (hk hn).mp hn'⟩, rfl⟩
  · rintro _ ⟨n, ⟨hn, hn'⟩, rfl⟩
    exact single_neg_smul_corootVector_mem_cartanCurveTangentSpan (by simp [hb]) hn
      ((hk hn).mpr hn') 1

/-! ### Products of groups -/

section Product

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {G : κ → CommHopfAlgCat.{u} k}
  [∀ l, Algebra.FiniteType k (G l)] {s : κ → ℕ} {n : ℕ} (S : ∀ l, SplitMaximalTorus k (G l) (s l))
  {ι Y : κ → Type*} [∀ l, AddCommGroup (Y l)]
  {P : ∀ l, RootDatum (ι l) (ULift.{u} (Fin (s l)) →₀ ℤ) (Y l)}
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (e : (RootPairing.pi P).Equiv Q) (b : ∀ l, (P l).Base) {μ y : Y'}

/-- The vectors `t⁻ⁿ H_i` of a product are those of its factors. -/
private theorem single_smul_mapValue_corootVector_pi (l : κ) (i : ι l) (m : ℤ) :
    (HahnSeries.single m 1 : k⸨X⸩) • Derivation.mapValue (Algebra.ofId k k⸨X⸩)
        ((pi S e.weightEquiv.toAddEquiv).corootVector Q (e.indexEquiv ⟨l, i⟩)) =
      derivationComp (CommHopfAlgCat.projectFactor.{u, u} k G l).hom
        ((HahnSeries.single m 1 : k⸨X⸩) • Derivation.mapValue (Algebra.ofId k k⸨X⸩)
          ((S l).corootVector (P l) i)) := by
  rw [corootVector_pi S e, Derivation.mapValue_derivationComp, ← derivationCompLieHom_apply,
    ← derivationCompLieHom_apply, map_smul]

/-- **The Cartan directions of a product of groups** are the sum of those of the factors, embedded
in the Lie algebra of the product. Here `y` lies in the saturated set of `μ`. The sum is direct by
`TauCeti.SplitMaximalTorus.mem_cartanCurveTangentSpan_pi_iff`. -/
theorem cartanCurveTangentSpan_pi
    (hy : y ∈ Q.flip.saturatedSet ((Base.pi b).map e).flip μ) :
    (pi S e.weightEquiv.toAddEquiv).cartanCurveTangentSpan ((Base.pi b).map e) μ y =
      ⨆ l, ((S l).cartanCurveTangentSpan (b l) (e.coweightMap μ l) (e.coweightMap y l)).map
        (derivationComp (CommHopfAlgCat.projectFactor.{u, u} k G l).hom) := by
  have hlen (l : κ) (i : ι l) :
      Q.flip.saturatedStringLength ((Base.pi b).map e).flip μ y
          (Q.reflectionPerm (e.indexEquiv ⟨l, i⟩) (e.indexEquiv ⟨l, i⟩)) =
        (P l).flip.saturatedStringLength (b l).flip (e.coweightMap μ l) (e.coweightMap y l)
          ((P l).reflectionPerm i i) := by
    rw [← RootPairing.Hom.indexEquiv_reflectionPerm, reflectionPerm_pi_mk_mk,
      ← Equiv.saturatedStringLength_flip_coweightMap]
    exact saturatedStringLength_flip_pi (fun j _ ↦ mem_saturatedSet_flip_pi_iff.mp
      (e.coweightMap_mem_saturatedSet_flip_iff.mpr hy) j) _
  have hsupp (l : κ) (i : ι l) :
      e.indexEquiv ⟨l, i⟩ ∈ ((Base.pi b).map e).support ↔ i ∈ (b l).support := by
    classical
    simp [Base.support_map_eq]
  refine le_antisymm (cartanCurveTangentSpan_le_iff.mpr fun i hi m hm hm' ↦ ?_)
    (iSup_le fun l ↦ Submodule.map_le_iff_le_comap.mpr <|
      cartanCurveTangentSpan_le_iff.mpr fun i hi m hm hm' ↦ ?_)
  · obtain ⟨⟨l, i⟩, rfl⟩ := e.indexEquiv.surjective i
    rw [hlen] at hm'
    rw [single_smul_mapValue_corootVector_pi S e]
    exact Submodule.mem_iSup_of_mem l <| Submodule.mem_map_of_mem <|
      single_neg_smul_corootVector_mem_cartanCurveTangentSpan ((hsupp l i).mp hi) hm hm' 1
  · rw [← hlen] at hm'
    rw [Submodule.mem_comap, ← single_smul_mapValue_corootVector_pi S e]
    exact single_neg_smul_corootVector_mem_cartanCurveTangentSpan ((hsupp l i).mpr hi) hm hm' 1

/-- **The Cartan directions of a product of groups are the direct sum of those of the factors.** Let
`y` lie in the saturated set of `μ`. A vector in the Lie algebra of the product, which is the
product of the Lie algebras of the factors, belongs to `C^cur_{y,μ}` exactly when each of its
components belongs to this submodule for the corresponding components of `y` and `μ`. -/
theorem mem_cartanCurveTangentSpan_pi_iff
    (hy : y ∈ Q.flip.saturatedSet ((Base.pi b).map e).flip μ)
    {x : Derivation k (CommHopfAlgCat.iteratedTensorProduct.{u, u} k G) (Bialgebra.CounitAlgebra k
      (CommHopfAlgCat.iteratedTensorProduct.{u, u} k G) k⸨X⸩)} :
    x ∈ (pi S e.weightEquiv.toAddEquiv).cartanCurveTangentSpan ((Base.pi b).map e) μ y ↔
      ∀ l, derivationComp (CommHopfAlgCat.includeFactor.{u, u} k G l).hom x ∈
        (S l).cartanCurveTangentSpan (b l) (e.coweightMap μ l) (e.coweightMap y l) := by
  -- Under `Lie (∏ G l) ≃ ∏ Lie (G l)` the embedding of a factor is `LinearMap.single`.
  let E := (CommHopfAlgCat.derivationPiLieEquiv.{u, u} k G k⸨X⸩).toLinearEquiv.restrictScalars k
  have hE (l : κ) :
      E.toLinearMap ∘ₗ derivationComp (CommHopfAlgCat.projectFactor.{u, u} k G l).hom =
        LinearMap.single k (fun l ↦ Derivation k (G l) (Bialgebra.CounitAlgebra k (G l) k⸨X⸩)) l :=
    LinearMap.ext fun d ↦ by simp [E]
  have hx (S : Submodule k _) : x ∈ S ↔ E x ∈ S.map E.toLinearMap := by
    rw [Submodule.mem_map_equiv, E.symm_apply_apply]
  rw [cartanCurveTangentSpan_pi S e b hy, hx, Submodule.map_iSup]
  simp_rw [← Submodule.map_comp, hE]
  rw [Submodule.iSup_map_single, Submodule.mem_pi]
  exact forall_congr' fun l ↦ by simp [E]

end Product

namespace RootGroups

variable (D : T.RootGroups P)

/-- **The Cartan directions lie in the curve span.** Let `Z` be a subfunctor of `Gr_G` which is
stable under the root groups `x_{-i}` for the simple roots `α_i`, regarded as groups of constant
loops. Let `y` be a dominant coweight. If `y` lies in the saturated set of `μ`, assume that `Z`
contains the affine root curves `a ↦ t^y x_i(t⁻ʲ a)` and `a ↦ t^y x_{-i}(t⁻ʲ a)` for the simple
roots `α_i` and all `j` up to the string length of `y` in the direction `α_i` and `-α_i`,
respectively. Then `C^cur_{y,μ}` lies in the span of the derivatives of formal curves in `Z` through
`t^y`. -/
theorem cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan
    {Z : Subfunctor (loopGrassmannian k H).obj}
    (hZ : ∀ i ∈ b.support, IsConstantLoopStable (D.rootHom (P.reflectionPerm i i)).hom Z)
    (hcurve : y ∈ P.flip.saturatedSet b.flip μ → ∀ i ∈ b.support, ∀ j : ℤ,
      j ≤ P.flip.saturatedStringLength b.flip μ y i →
        Subfunctor.range (D.affineRootCurve y i j) ≤ Z)
    (hcurve' : y ∈ P.flip.saturatedSet b.flip μ → ∀ i ∈ b.support, ∀ j : ℤ,
      j ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i) →
        Subfunctor.range (D.affineRootCurve y (P.reflectionPerm i i) j) ≤ Z)
    (hy : y ∈ dominantChamber P.flip b.flip) :
    T.cartanCurveTangentSpan b μ y ≤ loopGrassmannianCurveTangentSpan Z
      (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  by_cases hmem : y ∈ P.flip.saturatedSet b.flip μ
  · refine cartanCurveTangentSpan_le_iff.mpr fun i hi n _ hn ↦ ?_
    have hy : 0 ≤ P.toLinearMap (P.root i) y := (mem_dominantChamber_flip_iff P b y).mp hy i hi
    -- The two string lengths differ by `⟨α_i, y⟩`.
    have hk := saturatedStringLength_eq_add_reflectionPerm_self hmem (i := i)
      (m := P.toLinearMap (P.root i) y) (by simp)
    rw [flip_reflectionPerm] at hk
    exact D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg (hZ i hi) hy
      (hcurve hmem i hi _ (by omega)) (hcurve' hmem i hi _ (by omega)) 1
  · rw [cartanCurveTangentSpan_eq_bot_of_notMem_saturatedSet hy hmem]
    exact bot_le

include D in
/-- **The Cartan directions of `Gr_{≤μ}`.** If `y` is a dominant coweight, then `C^cur_{y,μ}` lies
in the span of the derivatives of formal curves in `Gr_{≤μ}` through `t^y`. -/
theorem cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan_schubertSubfunctor
    (hy : y ∈ dominantChamber P.flip b.flip) :
    T.cartanCurveTangentSpan b μ y ≤ loopGrassmannianCurveTangentSpan (T.schubertSubfunctor b μ)
      (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) :=
  D.cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan
    (fun _ _ ↦ T.isConstantLoopStable_schubertSubfunctor b μ _)
    (fun hmem _ _ _ ↦ D.range_affineRootCurve_le_schubertSubfunctor hmem)
    (fun hmem _ _ _ ↦ D.range_affineRootCurve_le_schubertSubfunctor hmem) hy

end RootGroups

end TauCeti.SplitMaximalTorus
