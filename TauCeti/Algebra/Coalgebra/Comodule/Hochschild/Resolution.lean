/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex
public import TauCeti.Algebra.Homology.Single.Kernel
import Mathlib.Tactic.Module

/-!
# The cobar resolution of a comodule

Let `H` be a coalgebra over a commutative ring `R` and `M` a right `H`-comodule with coaction `ρ`.
The cobar resolution of `M` is the complex of cofree comodules

`M ⊗ H → M ⊗ H ⊗ H → M ⊗ H ⊗ H ⊗ H → ⋯`

whose term of degree `n` is the cofree comodule on the Hochschild cochains `M ⊗ H^⊗n`, with the
comodule structure on the last factor. Its differential applies `ρ` on `M`, then the
comultiplication on each factor `H`, with alternating signs. It is augmented by the coaction
`M → M ⊗ H` (`TauCeti.Comodule.toCobarResolution`).

The augmented complex is exact over any coalgebra: applying the counit to the last factor is a
contracting homotopy (`TauCeti.Comodule.cofreeCounit_cobarDifferential_succ`). Over a flat
coalgebra, comodules form an abelian category and the coaction `M[0] ⟶ cobarResolution` is a
resolution of `M` by cofree comodules. When `H` is a bialgebra, its invariants recover the
Hochschild complex of `M`:
an invariant of the cofree comodule `N ⊗ H` is `n ⊗ 1`, and on such elements the cobar
differential is the Hochschild differential, whose last coface appends `1`. This is the input
that identifies Hochschild cohomology with the right derived functors of the invariants.

## Main declarations

* `TauCeti.Comodule.cobarDifferential`: the cobar differential, defined recursively as the
  coaction in degree zero and, in degree `n + 1`, the previous differential tensored with `H` plus
  the signed cofree coaction.
* `TauCeti.Comodule.cobarDifferential_eq_sum`: for a bialgebra, the cobar differential is the
  alternating sum of all Hochschild cofaces but the last.
* `TauCeti.Comodule.hochschildDifferential_eq_cobarDifferential_add`: the Hochschild differential
  is the cobar differential plus the signed last coface.
* `TauCeti.Comodule.cobarDifferential_exact`: exactness at each positive cochain degree.
* `TauCeti.Comodule.cobarResolution`: the cobar resolution, a complex of cofree comodules.
* `TauCeti.Comodule.toCobarResolution`: the coaction `M[0] ⟶ cobarResolution`.
* `TauCeti.Comodule.quasiIso_toCobarResolution`: over a flat coalgebra it is a quasi-isomorphism.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
* Y. Doi, *Homological coalgebra*, J. Math. Soc. Japan 33 (1981), §1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable (R : Type u) (H : Type v) (M : Type (max v w))
variable [CommRing R] [AddCommGroup M] [Module R M]

section Coalgebra

variable [AddCommMonoid H] [Module R H] [Coalgebra R H]
variable [Comodule R H M]

/-! ### The cobar differential -/

/-- The cobar differential applies the coefficient coaction in degree zero. In successor
degrees it tensors the previous differential with `H` and adds the signed cofree coaction. -/
noncomputable def cobarDifferential :
    (n : ℕ) → (hochschildCochains R H M n →ₗ[R] hochschildCochains R H M (n + 1))
  | 0 => coact (R := R) (C := H) (M := M)
  | n + 1 => (cobarDifferential n).rTensor H +
      (-1 : R) ^ (n + 1) • cofreeCoact R H (hochschildCochains R H M n)

/-- The cobar differential out of degree zero is the coaction. -/
@[simp]
theorem cobarDifferential_zero :
    cobarDifferential R H M 0 = coact (R := R) (C := H) (M := M) :=
  (rfl)

/-- The cobar differential in degree `n + 1` is the cobar differential in degree `n` tensored
with `H`, plus `(-1)ⁿ⁺¹` times the cofree coaction. -/
theorem cobarDifferential_succ (n : ℕ) :
    cobarDifferential R H M (n + 1) = (cobarDifferential R H M n).rTensor H +
      (-1 : R) ^ (n + 1) • cofreeCoact R H (hochschildCochains R H M n) :=
  (rfl)

/-- The cobar differential in degree `n + 1` on `x ⊗ h` is the cobar differential of `x`
tensored with `h`, plus `(-1)ⁿ⁺¹` times the comultiplication of `h`. -/
theorem cobarDifferential_succ_tmul (n : ℕ) (x : hochschildCochains R H M n) (h : H) :
    cobarDifferential R H M (n + 1) (x ⊗ₜ[R] h) =
      (cobarDifferential R H M n x ⊗ₜ[R] h : hochschildCochains R H M (n + 2)) +
        (-1 : R) ^ (n + 1) • ((TensorProduct.assoc R (hochschildCochains R H M n) H H).symm
          (x ⊗ₜ[R] Coalgebra.comul h) : hochschildCochains R H M (n + 2)) := by
  rw [cobarDifferential_succ, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.smul_apply, cofreeCoact_tmul]

attribute [local instance] cofree

namespace Cohomology

variable {R : Type u} [CommRing R]
variable {H : Type v} [AddCommMonoid H] [Module R H] [Coalgebra R H]
variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]
variable {N : Type (max v w)} [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The map induced by a comodule morphism commutes with the cobar differential. -/
theorem cobarDifferential_comp_cochainsMap (f : Hom R H M N) (n : ℕ) :
    cobarDifferential.{u, v, max v w} R H N n ∘ₗ cochainsMap f n =
      cochainsMap f (n + 1) ∘ₗ cobarDifferential.{u, v, max v w} R H M n := by
  induction n with
  | zero =>
    rw [cobarDifferential_zero, cobarDifferential_zero, cochainsMap_succ, cochainsMap_zero]
    exact (Hom.map_coact f).symm
  | succ n ih =>
    have htensor :
        (cobarDifferential.{u, v, max v w} R H N n).rTensor H ∘ₗ cochainsMap f (n + 1) =
          cochainsMap f (n + 2) ∘ₗ (cobarDifferential.{u, v, max v w} R H M n).rTensor H := by
      simpa only [cochainsMap_succ, LinearMap.rTensor_comp] using congrArg (·.rTensor H) ih
    have hcoact :
        cofreeCoact R H (hochschildCochains.{u, v, max v w} R H N n) ∘ₗ cochainsMap f (n + 1) =
          cochainsMap f (n + 2) ∘ₗ
            cofreeCoact R H (hochschildCochains.{u, v, max v w} R H M n) := by
      simpa only [cochainsMap_succ] using
        (cofreeCoact_comp_rTensor (R := R) (C := H) (cochainsMap f n))
    rw [cobarDifferential_succ, cobarDifferential_succ, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.comp_smul, htensor, hcoact]

/-- The cobar differential commutes with the map on individual cochains. -/
theorem cobarDifferential_cochainsMap_apply (f : Hom R H M N) (n : ℕ)
    (x : hochschildCochains.{u, v, max v w} R H M n) :
    cobarDifferential R H N n (cochainsMap f n x) =
      cochainsMap f (n + 1) (cobarDifferential R H M n x) :=
  LinearMap.congr_fun (cobarDifferential_comp_cochainsMap f n) x

end Cohomology

/-- The cobar differential out of degree `n + 1`, as a morphism between the cofree comodules on
the Hochschild cochains of degrees `n` and `n + 1`. -/
noncomputable def cobarHom (n : ℕ) :
    Hom R H (hochschildCochains R H M (n + 1)) (hochschildCochains R H M (n + 2)) where
  toLinearMap := cobarDifferential R H M (n + 1)
  map_coact := by
    -- Both coactions are the cofree coactions. The first summand of the cobar differential is
    -- natural, and the second is coassociativity of the cofree coaction.
    -- Unfold the cofree instance in the morphism goal to expose its coaction.
    change (cobarDifferential R H M (n + 1)).rTensor H ∘ₗ
        cofreeCoact R H (hochschildCochains R H M n) =
      cofreeCoact R H (hochschildCochains R H M (n + 1)) ∘ₗ cobarDifferential R H M (n + 1)
    rw [cobarDifferential_succ, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      ← cofreeCoact_comp_rTensor, LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    congr 2
    simpa only [cofree_coact, cofreeCoact_def, LinearMap.comp_assoc] using
      (coact_coassoc_symm (R := R) (C := H)
        (M := hochschildCochains R H M n ⊗[R] H)).symm

/-- The underlying linear map of `cobarHom` is the cobar differential. -/
@[simp]
theorem cobarHom_toLinearMap (n : ℕ) :
    (cobarHom R H M n).toLinearMap = cobarDifferential R H M (n + 1) :=
  (rfl)

/-- The cobar morphism acts as the cobar differential. -/
@[simp]
theorem cobarHom_apply (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    cobarHom R H M n x = cobarDifferential R H M (n + 1) x :=
  (rfl)

/-- The cobar differential squares to zero, as an equality of linear maps. -/
@[simp]
theorem cobarDifferential_comp_cobarDifferential (n : ℕ) :
    cobarDifferential R H M (n + 1) ∘ₗ cobarDifferential R H M n = 0 := by
  induction n with
  | zero =>
    have hc : cofreeCoact R H M ∘ₗ coact (R := R) (C := H) (M := M) =
        (coact (R := R) (C := H) (M := M)).rTensor H ∘ₗ coact :=
      coact_coassoc_symm
    rw [cobarDifferential_succ, cobarDifferential_zero, LinearMap.add_comp,
      LinearMap.smul_comp, pow_one, hc]
    module
  | succ n ih =>
    -- The cofree structures in `cobarHom` identify its compatibility law with this equation.
    have hc : (cobarDifferential R H M (n + 1)).rTensor H ∘ₗ
        cofreeCoact R H (hochschildCochains R H M n) =
      cofreeCoact R H (hochschildCochains R H M (n + 1)) ∘ₗ
        cobarDifferential R H M (n + 1) := (cobarHom R H M n).map_coact
    rw [cobarDifferential_succ R H M (n + 1), LinearMap.add_comp, LinearMap.smul_comp]
    nth_rw 2 [cobarDifferential_succ R H M n]
    rw [LinearMap.comp_add, LinearMap.comp_smul, ← LinearMap.rTensor_comp, ih,
      LinearMap.rTensor_zero, hc, pow_succ (-1 : R) (n + 1)]
    module

/-- The cobar differential squares to zero on cochains. -/
@[simp]
theorem cobarDifferential_cobarDifferential (n : ℕ) (x : hochschildCochains R H M n) :
    cobarDifferential R H M (n + 1) (cobarDifferential R H M n x) = 0 :=
  LinearMap.congr_fun (cobarDifferential_comp_cobarDifferential R H M n) x

/-- Applying the counit to the last factor is a contracting homotopy of the augmented cobar
complex: `ε (d x) = d (ε x) + (-1)ⁿ⁺¹ x` for a cochain `x` of degree `n + 1`. -/
theorem cofreeCounit_cobarDifferential_succ (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    cofreeCounit R H (hochschildCochains R H M (n + 1)) (cobarDifferential R H M (n + 1) x) =
      cobarDifferential R H M n (cofreeCounit R H (hochschildCochains R H M n) x) +
        (-1 : R) ^ (n + 1) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul x h =>
    -- The counit law of the cofree comodule `x ⊗ h ↦ ∑ (x ⊗ h₁) ⊗ h₂`.
    let := cofree R H (hochschildCochains R H M n)
    have hε : cofreeCounit R H (hochschildCochains R H M (n + 1))
        ((TensorProduct.assoc R (hochschildCochains R H M n) H H).symm
          (x ⊗ₜ[R] Coalgebra.comul h)) = x ⊗ₜ[R] h :=
      rid_lTensor_counit_coact (R := R) (C := H) (M := hochschildCochains R H M n ⊗[R] H)
        (x ⊗ₜ[R] h)
    rw [cobarDifferential_succ_tmul, map_add, map_smul, hε, cofreeCounit_tmul, cofreeCounit_tmul,
      map_smul]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
    abel

/-- The augmented cobar complex is exact at the cochains of degree `n + 1`: a cochain with
zero cobar differential is a cobar differential. No flatness is needed. Injectivity at `M`
is given separately by `coact_injective`. -/
theorem cobarDifferential_exact (n : ℕ) :
    Function.Exact (cobarDifferential R H M n) (cobarDifferential R H M (n + 1)) := by
  intro z
  refine ⟨fun hz ↦ ⟨-((-1 : R) ^ (n + 1) • cofreeCounit R H (hochschildCochains R H M n) z), ?_⟩,
    fun ⟨y, hy⟩ ↦ hy ▸ cobarDifferential_cobarDifferential R H M n y⟩
  -- The contracting homotopy gives `d (ε z) + (-1)ⁿ⁺¹ z = ε (d z) = 0`.
  have h := cofreeCounit_cobarDifferential_succ R H M n z
  rw [hz, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
  rw [map_neg, map_smul, h, smul_neg, neg_neg, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

/-! ### The cobar resolution as a complex of comodules -/

attribute [local instance] cofree

/-- Consecutive cobar morphisms compose to zero. -/
theorem cobarHom_comp_cobarHom (n : ℕ) :
    ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M n) ≫
      ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M (n + 1)) = 0 :=
  ComoduleCat.hom_ext R H fun x ↦ by
    rw [ComoduleCat.comp_apply, ComoduleCat.zero_apply, ComoduleCat.ofHom_apply,
      ComoduleCat.ofHom_apply, cobarHom_apply, cobarHom_apply]
    exact cobarDifferential_cobarDifferential R H M (n + 1) x

/-- The cobar resolution of a comodule `M`: the complex of cofree comodules
`M ⊗ H → M ⊗ H ⊗ H → ⋯` with the comodule structure on the last factor and the cobar
differential. Its term of degree `n` is the cofree comodule on the Hochschild `n`-cochains. -/
-- Exposed so that its terms unfold to cofree comodules on cochains in element-level statements.
@[expose] noncomputable def cobarResolution : CochainComplex (ComoduleCat.{u, v, max v w} R H) ℕ :=
  CochainComplex.of (fun n ↦ ComoduleCat.cofree R H (hochschildCochains R H M n))
    (fun n ↦ ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M n))
    (cobarHom_comp_cobarHom R H M)

/-- The term of degree `n` of the cobar resolution is the cofree comodule on the Hochschild
`n`-cochains. -/
@[simp]
theorem cobarResolution_X (n : ℕ) :
    (cobarResolution R H M).X n = ComoduleCat.cofree R H (hochschildCochains R H M n) :=
  (rfl)

/-- The differential of the cobar resolution out of degree `n` is the cobar differential out of
the Hochschild cochains of degree `n + 1`, as a morphism of cofree comodules. -/
@[simp]
theorem cobarResolution_d (n : ℕ) :
    (cobarResolution R H M).d n (n + 1) = ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M n) :=
  CochainComplex.of_d (fun n ↦ ComoduleCat.cofree R H (hochschildCochains.{u, v, w} R H M n))
    (fun n ↦ ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M n)) n

/-- The differential of the cobar resolution acts on cochains as the cobar differential. -/
theorem cobarResolution_d_apply (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    (cobarResolution R H M).d n (n + 1) x = cobarDifferential R H M (n + 1) x := by
  rw [cobarResolution_d]
  -- Identify the complex objects with the cofree comodules before rewriting applications.
  change ComoduleCat.ofHom (R := R) (C := H) (cobarHom R H M n) x = _
  rw [ComoduleCat.ofHom_apply, cobarHom_apply]

/-- The coaction `M[0] ⟶ cobarResolution M`, the augmentation of the cobar resolution. -/
noncomputable def toCobarResolution :
    (CochainComplex.single₀ _).obj (ComoduleCat.of R H M) ⟶ cobarResolution R H M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeUnit (R := R) (C := H) M), by
      rw [cobarResolution_d]
      refine ComoduleCat.hom_ext R H fun m ↦ ?_
      have h := cobarDifferential_cobarDifferential R H M 0 m
      rw [cobarDifferential_zero] at h
      -- Identify the complex objects and bundled composition with their comodule maps.
      change cobarHom R H M 0 (Hom.cofreeUnit (R := R) (C := H) M m) = 0
      rw [cobarHom_apply, Hom.cofreeUnit_apply]
      exact h⟩

/-- In degree zero, the augmentation of the cobar resolution is the coaction. -/
@[simp]
theorem toCobarResolution_f_zero :
    (toCobarResolution R H M).f 0 =
      ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeUnit (R := R) (C := H) M) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable [Module.Flat R H]

/-- Over a flat coalgebra, the cobar resolution is a resolution of `M`: its augmentation
`M[0] ⟶ cobarResolution M` is a quasi-isomorphism. -/
instance quasiIso_toCobarResolution : QuasiIso (toCobarResolution R H M) := by
  rw [quasiIso_iff]
  rintro (_ | n)
  · rw [CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero]
    refine ⟨ComoduleCat.shortComplex_exact _ ?_, ?_⟩
    · intro z
      have h := cobarDifferential_exact R H M 0 z
      rw [cobarDifferential_zero] at h
      -- Identify the single-complex source and the cofree target before rewriting applications.
      change (cobarHom R H M 0).toLinearMap z = 0 ↔
        z ∈ Set.range (Hom.cofreeUnit (R := R) (C := H) M).toLinearMap
      rw [cobarHom_toLinearMap, Hom.cofreeUnit_toLinearMap]
      exact h
    · rw [toCobarResolution_f_zero]
      exact ComoduleCat.mono_cofreeUnit.{u, v, w} (k := R) (C := H) M
  · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp)
        (by simp)]
    refine ComoduleCat.shortComplex_exact _ fun z ↦ ?_
    simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
      HomologicalComplex.shortComplexFunctor'_obj_g, cobarResolution_d]
    -- Identify the short-complex terms and bundled maps with their cofree comodule maps.
    change (cobarHom R H M (n + 1)).toLinearMap z = 0 ↔
      z ∈ Set.range (cobarHom R H M n).toLinearMap
    rw [cobarHom_toLinearMap, cobarHom_toLinearMap]
    exact cobarDifferential_exact R H M (n + 1) z

end Coalgebra

section Bialgebra

variable {R H M}
variable [Semiring H] [Bialgebra R H] [Comodule R H M]

variable (R H M)

/-- For a bialgebra, the cobar differential is the alternating sum of the cofaces other than
the last. -/
theorem cobarDifferential_eq_sum (n : ℕ) :
    cobarDifferential R H M n =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface R H M n i.castSucc := by
  induction n with
  | zero =>
    rw [cobarDifferential_zero, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      hochschildCoface_zero_castSucc]
  | succ n ih =>
    apply TensorProduct.ext'
    intro x h
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [cobarDifferential_succ_tmul, ih, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.sum_apply, TensorProduct.sum_tmul]
    simp only [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
      Int.cast_neg, Int.cast_one, hochschildCoface_succ_castSucc_castSucc,
      LinearMap.rTensor_tmul, Fin.val_castSucc, Fin.val_last, TensorProduct.smul_tmul']
    rw [hochschildCoface_succ_castSucc_last_tmul]

/-- The Hochschild differential is the cobar differential plus the signed last coface, which
appends the unit of `H`. -/
theorem hochschildDifferential_eq_cobarDifferential_add (n : ℕ) :
    hochschildDifferential R H M n =
      cobarDifferential R H M n + (-1 : ℤ) ^ (n + 1) • hochschildCoface R H M n (Fin.last _) := by
  simp only [hochschildDifferential_def, Fin.sum_univ_castSucc, cobarDifferential_eq_sum,
    Fin.val_last, Fin.val_castSucc]

/-- The Hochschild differential of a cochain `x` is its cobar differential plus
`(-1)ⁿ⁺¹ (x ⊗ 1)`. -/
theorem hochschildDifferential_apply_eq_cobarDifferential_add (n : ℕ)
    (x : hochschildCochains R H M n) :
    hochschildDifferential R H M n x =
      cobarDifferential R H M n x + (-1 : R) ^ (n + 1) • (x ⊗ₜ[R] (1 : H) :
        hochschildCochains R H M (n + 1)) := by
  rw [hochschildDifferential_eq_cobarDifferential_add, LinearMap.add_apply,
    LinearMap.smul_apply, hochschildCoface_last_apply, ← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The cobar differential of `x ⊗ 1` is `d' x ⊗ 1 + (-1)ⁿ⁺¹ (x ⊗ 1 ⊗ 1)`. -/
theorem cobarDifferential_succ_tmul_one (n : ℕ) (x : hochschildCochains R H M n) :
    cobarDifferential R H M (n + 1) (x ⊗ₜ[R] (1 : H)) =
      (cobarDifferential R H M n x ⊗ₜ[R] (1 : H) : hochschildCochains R H M (n + 2)) +
        (-1 : R) ^ (n + 1) • ((x ⊗ₜ[R] (1 : H)) ⊗ₜ[R] (1 : H) :
          hochschildCochains R H M (n + 2)) := by
  rw [cobarDifferential_succ_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.assoc_symm_tmul]

end Bialgebra

end TauCeti.Comodule
