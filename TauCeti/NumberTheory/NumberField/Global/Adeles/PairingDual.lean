/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Pontryagin self-duality of adelic vector spaces

Let `K` be a number field with adele ring `𝔸`, let `V` be a finite-dimensional `K`-vector space
with a nondegenerate bilinear form `B`, and let `V_𝔸 = 𝔸 ⊗[K] V`, with its module topology over
`𝔸` and the base-changed form `B_𝔸 = B.baseChange 𝔸`. For a nontrivial continuous additive
character `ψ` of `𝔸` trivial on `K`, for instance the standard character `adeleAddChar K`:

* `y ↦ (x ↦ ψ (B_𝔸 x y))` is an isomorphism of topological groups from `V_𝔸` onto its
  Pontryagin dual (`TauCeti.GlobalNumberFields.adeleTensorPairingContinuousMulEquiv`);
* the annihilator of `V`, embedded as `v ↦ 1 ⊗ v`, is `V`
  (`TauCeti.GlobalNumberFields.forall_baseChange_one_tmul_eq_one_iff`);
* hence every continuous character of `V_𝔸` trivial on `V` is `x ↦ ψ (B_𝔸 x (1 ⊗ w))` for exactly
  one `w ∈ V` (`TauCeti.GlobalNumberFields.existsUnique_eq_baseChange_one_tmul`).

Independently of `B` and `ψ`, `V` is discrete and cocompact in `V_𝔸`: a compact set meets it in
finitely many points and a compact set of representatives exists
(`TauCeti.GlobalNumberFields.finite_preimage_one_tmul_of_isCompact`,
`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_one_tmul_mem`); both follow
coordinatewise from the case of `K ⊆ 𝔸`.

The case `V = K`, `B (x, y) = x y` is `TauCeti.GlobalNumberFields.adeleRing_selfDual`, and the
general case reduces to it through a basis of `V`. Every continuous character of `𝔸` is `ψ (a ·)`
and `ψ` is primitive, so the pairing map of the finite free `𝔸`-module `V_𝔸` is bijective
(`AddChar.pairingDual_bijective_of_isPrimitive`), the form `B_𝔸` being perfect
(`LinearMap.BilinForm.bijective_flip_baseChange`). For the annihilator, pairing `y` with
`1 ⊗ t • eᵢ'`, where `(eᵢ')` is the `B`-dual basis of a basis `(eᵢ)` of `V` and `t ∈ K`, gives
`ψ (t cᵢ)` for the `i`-th coordinate `cᵢ` of `y` in the basis `(1 ⊗ eᵢ)`; so each `cᵢ` lies in
the annihilator `K` of `K` in `𝔸`.

## Main definitions

* `TauCeti.GlobalNumberFields.adeleTensorPairingContinuousMulEquiv`: the topological isomorphism
  `y ↦ ψ (B_𝔸 (·, y))` of `V_𝔸` onto its Pontryagin dual.

## Main results

* `TauCeti.GlobalNumberFields.adeleTensorPairingDual_bijective`: the pairing map is bijective.
* `TauCeti.GlobalNumberFields.forall_baseChange_one_tmul_eq_one_iff`: `V^⊥ = V`.
* `TauCeti.GlobalNumberFields.existsUnique_eq_baseChange_one_tmul`: the continuous characters
  of `V_𝔸` trivial on `V` are the `ψ (B_𝔸 (·, 1 ⊗ w))`, `w ∈ V`, each for exactly one `w`.
* `TauCeti.GlobalNumberFields.finite_preimage_one_tmul_of_isCompact`,
  `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_one_tmul_mem`: `V` is discrete
  and cocompact in `V_𝔸`.
* `TauCeti.GlobalNumberFields.adeleTensor_selfDual`: the self-duality of `V_𝔸` and `V^⊥ = V` for
  every nontrivial continuous character of `𝔸` trivial on `K`, in the form of `adeleRing_selfDual`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter IV, §2.

The Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo, commit
6dfe34ef2e) proves the one-dimensional annihilator statement `K^⊥ = K`
(`adeleCharacter_annihilator_diagonal` in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`); it has no
version for a vector space with a pairing.
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  {ψ : AddChar 𝔸[K] Circle} {B : LinearMap.BilinForm K V}

variable (B) in
/-- The base change of a bilinear form to `V_𝔸 = 𝔸 ⊗[K] V` is jointly continuous for the module
topology. -/
theorem continuous_baseChange_adele :
    Continuous fun p : (𝔸[K] ⊗[K] V) × (𝔸[K] ⊗[K] V) ↦ B.baseChange 𝔸[K] p.1 p.2 :=
  IsModuleTopology.continuous_bilinear_of_finite_left (B.baseChange 𝔸[K])

/-- **The adelic pairing map is bijective**: for a nontrivial continuous character `ψ` of `𝔸`
trivial on `K` and a nondegenerate form `B` on `V`, every continuous character of `V_𝔸` is
`x ↦ ψ (B_𝔸 x y)` for exactly one `y ∈ V_𝔸`. -/
theorem adeleTensorPairingDual_bijective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) :
    Bijective (AddChar.pairingDual ψ (B.baseChange 𝔸[K]) hψ (continuous_baseChange_adele B)) :=
  have := IsModuleTopology.toContinuousSMul 𝔸[K] (𝔸[K] ⊗[K] V)
  AddChar.pairingDual_bijective_of_isPrimitive hψ _
    (isPrimitive_of_forall_algebraMap_eq_one hψ h1 hK)
    (fun _ ↦ exists_eq_mulShift_of_forall_algebraMap_eq_one hψ h1 hK)
    (LinearMap.BilinForm.bijective_flip_baseChange hB)

/-- `V_𝔸 = 𝔸 ⊗[K] V` is locally compact for its module topology. -/
instance locallyCompactSpace_adeleTensor : LocallyCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.locallyCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

/-- `V_𝔸 = 𝔸 ⊗[K] V` is σ-compact for its module topology. -/
instance sigmaCompactSpace_adeleTensor : SigmaCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.sigmaCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

variable (ψ B) in
/-- **Pontryagin self-duality of `V_𝔸`**: for a nontrivial continuous character `ψ` of `𝔸` trivial
on `K` and a nondegenerate form `B` on `V`, `y ↦ (x ↦ ψ (B_𝔸 x y))` is an isomorphism of
topological groups from `V_𝔸 = 𝔸 ⊗[K] V` onto its Pontryagin dual. -/
def adeleTensorPairingContinuousMulEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) :
    Multiplicative (𝔸[K] ⊗[K] V) ≃ₜ* PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)) :=
  letI := IsModuleTopology.isTopologicalAddGroup 𝔸[K] (𝔸[K] ⊗[K] V)
  AddChar.pairingContinuousMulEquivOfBijective ψ _ hψ _
    (adeleTensorPairingDual_bijective hψ h1 hK hB)

/-- `adeleTensorPairingContinuousMulEquiv` sends `y` to the character `x ↦ ψ (B_𝔸 x y)`. -/
@[simp]
theorem adeleTensorPairingContinuousMulEquiv_apply_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) (y x : 𝔸[K] ⊗[K] V) :
    adeleTensorPairingContinuousMulEquiv ψ B hψ h1 hK hB (.ofAdd y) (.ofAdd x) =
      ψ (B.baseChange 𝔸[K] x y) := by
  let := IsModuleTopology.isTopologicalAddGroup 𝔸[K] (𝔸[K] ⊗[K] V)
  rw [adeleTensorPairingContinuousMulEquiv,
    AddChar.pairingContinuousMulEquivOfBijective_apply_apply]

omit [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] in
/-- **`V` is its own annihilator in `V_𝔸`**: for a nontrivial continuous character `ψ` of `𝔸`
trivial on `K` and a nondegenerate form `B` on `V`, an element `y ∈ V_𝔸` satisfies
`ψ (B_𝔸 (1 ⊗ v) y) = 1` for every `v ∈ V` exactly when `y = 1 ⊗ w` for some `w ∈ V`. -/
theorem forall_baseChange_one_tmul_eq_one_iff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) (y : 𝔸[K] ⊗[K] V) :
    (∀ v : V, ψ (B.baseChange 𝔸[K] (1 ⊗ₜ v) y) = 1) ↔
      y ∈ Set.range fun w : V ↦ (1 : 𝔸[K]) ⊗ₜ[K] w := by
  classical
  refine ⟨fun hy ↦ ?_, ?_⟩
  · let b := Module.finBasis K V
    let E := b.baseChange 𝔸[K]
    -- Each coordinate of `y` in the basis `1 ⊗ bᵢ` lies in the annihilator `K` of `K`.
    have hc (i : Fin (finrank K V)) : E.repr y i ∈ Set.range (algebraMap K 𝔸[K]) := by
      refine (forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one hψ h1 hK _).1
        fun t ↦ ?_
      have := hy (t • B.dualBasis hB b i)
      rwa [TensorProduct.tmul_smul, ← algebraMap_smul 𝔸[K] t, map_smul, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.BilinForm.baseChange_one_tmul_dualBasis] at this
    choose k hk using hc
    refine ⟨b.equivFun.symm k, E.ext_elem fun i ↦ ?_⟩
    rw [Basis.baseChange_repr_tmul, ← hk, Algebra.smul_def, mul_one,
      ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨w, rfl⟩ v
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
    exact hK _

/-- **Characters of `V_𝔸 / V`**: for a nontrivial continuous character `ψ` of `𝔸` trivial on `K`
and a nondegenerate form `B` on `V`, every continuous character `χ` of `V_𝔸` trivial on `V` is
`x ↦ ψ (B_𝔸 x (1 ⊗ w))` for exactly one `w ∈ V`. -/
theorem existsUnique_eq_baseChange_one_tmul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate)
    (χ : PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)))
    (hχ : ∀ v : V, χ (.ofAdd (1 ⊗ₜ v)) = 1) :
    ∃! w : V, ∀ x, χ (.ofAdd x) = ψ (B.baseChange 𝔸[K] x (1 ⊗ₜ w)) := by
  have : Nontrivial 𝔸[K] := inferInstanceAs (Nontrivial (InfiniteAdeleRing K × _))
  have hbij := adeleTensorPairingDual_bijective hψ h1 hK hB
  obtain ⟨y, rfl⟩ := hbij.2 χ
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  obtain ⟨w, rfl⟩ := (forall_baseChange_one_tmul_eq_one_iff hψ h1 hK hB y).1 fun v ↦ by
    rw [← hχ v, AddChar.pairingDual_apply_apply]
  refine ⟨w, fun x ↦ AddChar.pairingDual_apply_apply ..,
    fun w' hw' ↦ Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := 𝔸[K]) V ?_⟩
  refine Multiplicative.ofAdd.injective (hbij.1 (PontryaginDual.ext fun x ↦ ?_))
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  exact (AddChar.pairingDual_apply_apply ..).trans (hw' x).symm

/-! ### `V` is discrete and cocompact in `V_𝔸` -/

omit [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)]
  [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] in
/-- The coordinates of `1 ⊗ w` in a base-changed basis are the images of those of `w`. -/
private theorem equivFun_baseChange_one_tmul (b : Basis (Fin (finrank K V)) K V) (w : V) :
    (b.baseChange 𝔸[K]).equivFun (1 ⊗ₜ w) = algebraMap K 𝔸[K] ∘ b.equivFun w := by
  ext i
  simp [Algebra.smul_def]

/-- **`V` is discrete in `V_𝔸`**: a compact subset of `V_𝔸 = 𝔸 ⊗[K] V` contains `1 ⊗ w` for only
finitely many `w ∈ V`. -/
theorem finite_preimage_one_tmul_of_isCompact {s : Set (𝔸[K] ⊗[K] V)} (hs : IsCompact s) :
    {w : V | (1 : 𝔸[K]) ⊗ₜ[K] w ∈ s}.Finite := by
  let b := Module.finBasis K V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ((finite_setOf_comp_mem_of_isCompact (hs.image e.continuous)).preimage
    b.equivFun.injective.injOn).subset fun w hw ↦ ⟨_, hw, ?_⟩
  rw [TauCeti.ModuleTopology.equivFunHomeomorph_apply, equivFun_baseChange_one_tmul]

/-- **`V` is cocompact in `V_𝔸`**: there is a compact subset `D` of `V_𝔸 = 𝔸 ⊗[K] V` such that every
element of `V_𝔸` is translated into `D` by some `1 ⊗ w` with `w ∈ V`. -/
theorem exists_isCompact_forall_exists_sub_one_tmul_mem :
    ∃ D : Set (𝔸[K] ⊗[K] V), IsCompact D ∧ ∀ y, ∃ w : V, y - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ D := by
  obtain ⟨D, hD, hDK⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let b := Module.finBasis K V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ⟨e ⁻¹' Set.univ.pi fun _ ↦ D,
    e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ hD), fun y ↦ ?_⟩
  choose ξ hξ using fun i ↦ hDK ((b.baseChange 𝔸[K]).equivFun y i)
  refine ⟨b.equivFun.symm ξ, fun i _ ↦ ?_⟩
  rw [TauCeti.ModuleTopology.equivFunHomeomorph_apply, map_sub, equivFun_baseChange_one_tmul,
    LinearEquiv.apply_symm_apply]
  exact hξ i

variable (K) in
/-- **Self-duality of `V_𝔸`**: for a nondegenerate bilinear form `B` on a finite-dimensional
`K`-vector space `V` and every nontrivial continuous character `ψ` of `𝔸` trivial on `K`, the map
`y ↦ ψ (B_𝔸 (·, y))` is a homeomorphism of `V_𝔸 = 𝔸 ⊗[K] V` onto its Pontryagin dual under which
the annihilator of `V` is `V`. For `V = K` and `B (x, y) = x y` this is `adeleRing_selfDual`. -/
theorem adeleTensor_selfDual (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (ψ : PontryaginDual (Multiplicative 𝔸[K])) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (.ofAdd (algebraMap K 𝔸[K] ξ)) = 1) :
    ∃ e : 𝔸[K] ⊗[K] V ≃ₜ PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)),
      (∀ x y, e y (.ofAdd x) = ψ (.ofAdd (B.baseChange 𝔸[K] x y))) ∧
      ∀ y, (∀ v : V, ψ (.ofAdd (B.baseChange 𝔸[K] (1 ⊗ₜ v) y)) = 1) ↔
        y ∈ Set.range fun w : V ↦ (1 : 𝔸[K]) ⊗ₜ[K] w := by
  have h1' : ψ.toAddChar ≠ 1 := by rwa [Ne, PontryaginDual.toAddChar_eq_one_iff]
  have hK' (ξ : K) : ψ.toAddChar (algebraMap K 𝔸[K] ξ) = 1 := by
    rw [PontryaginDual.toAddChar_apply, hK]
  refine ⟨Homeomorph.ofAdd.trans (adeleTensorPairingContinuousMulEquiv ψ.toAddChar B
    ψ.continuous_toAddChar h1' hK' hB).toHomeomorph, fun x y ↦ ?_, fun y ↦ ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.ofAdd_apply, ContinuousMulEquiv.toHomeomorph_eq_coe,
      Homeomorph.coe_ofClass, adeleTensorPairingContinuousMulEquiv_apply_apply,
      PontryaginDual.toAddChar_apply]
  simpa only [PontryaginDual.toAddChar_apply] using
    forall_baseChange_one_tmul_eq_one_iff ψ.continuous_toAddChar h1' hK' hB y

end TauCeti.GlobalNumberFields
