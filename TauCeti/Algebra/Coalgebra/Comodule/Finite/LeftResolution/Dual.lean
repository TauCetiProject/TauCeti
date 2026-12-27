/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Free
public import TauCeti.Algebra.HopfAlgebra.Opposite
import TauCeti.LinearAlgebra.Contraction
import Mathlib.Basic.Finite.Sigma

/-!
# Left resolutions by duals of finite subcoalgebras of a Hopf algebra

Let `H` be a Hopf algebra with antipode `S` over a commutative ring `R`, and let `i : E → H` be a
coalgebra map from a coalgebra which is finite and projective over `R`. Then `E` is a comodule over
`H` by `e ↦ ∑ e₍₁₎ ⊗ i(e₍₂₎)`. If `H` is the coordinate ring of a group scheme `G` and `i` is
injective, this is a finite subrepresentation of the representation of `G` on its functions by
right translation. This file shows that the dual `E^∨` is the free comodule of rank one over the
coalgebra `Coop E`, which maps to `H` by `S ∘ i`.

So a finite projective representation `V` of `G` whose matrix coefficients lie in `S(E)` has a left
resolution, in general infinite, by finite direct sums of copies of `E^∨`. If `E` is the product of
finitely many coalgebras `E j`, then `E^∨` is the direct sum of the `(E j)^∨`.

## Main declarations

* `TauCeti.FGComoduleCat.dualCorestrict`: the dual of `E` as an `H`-comodule.
* `TauCeti.FGComoduleCat.corestrictFreeOneIso`: it is the free comodule of rank one over `Coop E`.
* `TauCeti.FGComoduleCat.dualCorestrictPiIso`: the dual of a finite product of coalgebras.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_dualCorestrict`: the resolutions.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §IX.2 and the proof of Proposition IX.5.1, for the use of such resolutions.
* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

variable (R E) in
/-- The module underlying the free comodule of rank one over the co-opposite coalgebra of `E` is the
dual of `E`: the tensor `φ ⊗ r` corresponds to the functional `e ↦ r φ(e)`. -/
noncomputable def freeCoopEquiv :
    WithConv (Module.Dual R (Coop E)) ⊗[R] R ≃ₗ[R] Module.Dual R E :=
  TensorProduct.rid R _ ≪≫ₗ WithConv.linearEquiv R _ ≪≫ₗ (Coop.linearEquiv R E).symm.dualMap

/-- The functional on `E` which corresponds to `φ ⊗ r` is `e ↦ r φ(e)`. -/
@[simp]
theorem freeCoopEquiv_tmul_apply (φ : WithConv (Module.Dual R (Coop E))) (r : R) (e : E) :
    freeCoopEquiv R E (φ ⊗ₜ r) e = r * φ.ofConv (Coop.mk e) := by
  simp [freeCoopEquiv]

variable [Coalgebra R E]

/-- Multiplication by `ψ` in the convolution algebra of `Coop E` sends the functional `φ` on `E` to
`e ↦ ∑ φ(e₍₁₎) ψ(e₍₂₎)`, the value of `ψ` on the matrix coefficient of `φ` and `e` in the regular
comodule. -/
theorem freeCoopEquiv_toConv_smul_apply (ψ : Module.Dual R (Coop E))
    (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) (e : E) :
    freeCoopEquiv R E (WithConv.toConv ψ • x) e =
      ψ (Coop.mk (matrixCoefficient (R := R) (C := E) (freeCoopEquiv R E x) e)) := by
  induction x with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul φ r =>
    rw [TensorProduct.smul_tmul', freeCoopEquiv_tmul_apply, smul_eq_mul, matrixCoefficient_def,
      instSelf_coact, LinearMap.convMul_def]
    simp only [LinearMap.comp_apply, Coop.comul_mk]
    induction Coalgebra.comul (R := R) e with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy, Coop.mk_add]
    | tmul a b => simp [mul_comm, mul_left_comm]

variable [Module.Finite R E] [Module.Projective R E]

attribute [local instance] Comodule.free

/-- Under `Comodule.freeCoopEquiv`, the coaction of the free comodule of rank one over `Coop E`
sends a functional `φ` on `E` to the linear map `e ↦ ∑ φ(e₍₁₎) e₍₂₎`. -/
theorem dualTensorHom_freeCoopEquiv_coact (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) (e : E) :
    dualTensorHom R E (Coop E) ((freeCoopEquiv R E).toLinearMap.rTensor _
      (coact (R := R) (C := Coop E) (M := WithConv (Module.Dual R (Coop E)) ⊗[R] R) x)) e =
      Coop.mk (matrixCoefficient (R := R) (C := E) (freeCoopEquiv R E x) e) := by
  apply Module.eval_apply_injective R
  ext ψ
  rw [Module.Dual.eval_apply, Module.Dual.eval_apply,
    ← LinearMap.tensorComponent_apply_eq_dualTensorHom, LinearMap.tensorComponent_rTensor,
    tensorComponent_free_coact]
  exact freeCoopEquiv_toConv_smul_apply ψ x e

end Comodule

namespace FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual Comodule.free

section Iso

variable {R : Type u} [CommSemiring R] {E : Type v} [AddCommMonoid E] [Module R E] [Coalgebra R E]
  [Module.Finite R E] [Module.Projective R E] {H : Type w} [Semiring H] [HopfAlgebra R H]

/-- The dual of a finite projective coalgebra `E`, regarded as a comodule over a Hopf algebra `H`
along a coalgebra map `i : E → H`. -/
noncomputable abbrev dualCorestrict (i : E →ₗc[R] H) : FGComoduleCat.{u, w, max u v} R H :=
  letI : Comodule R H E := Comodule.Corestrict i
  dual R H (of E)

/-- Let `i : E → H` be a coalgebra map into a Hopf algebra with antipode `S`. The free comodule of
rank one over the co-opposite coalgebra of `E`, regarded as an `H`-comodule along `S ∘ i`, is the
dual of the `H`-comodule `E`. -/
noncomputable def corestrictFreeOneIso (i : E →ₗc[R] H) :
    (corestrict i.antipodeComp).obj (freeOne R (Coop E)) ≅ dualCorestrict i :=
  letI : Comodule R H E := Comodule.Corestrict i
  isoOfLinearEquiv (M := (corestrict i.antipodeComp).obj (freeOne R (Coop E)))
    (N := dual R H (of E)) (Comodule.freeCoopEquiv R E) <| by
    refine LinearMap.ext fun x ↦ (dualTensorHom_bijective (R := R) (M := E) (N := H)).1 <|
      LinearMap.ext fun e ↦ ?_
    have h := Comodule.dualTensorHom_freeCoopEquiv_coact x e
    have h' := LinearMap.congr_fun (LinearMap.congr_fun
      (dualTensorHom_comp_lTensor (M := E) i.antipodeComp.toLinearMap)
      ((Comodule.freeCoopEquiv R E).toLinearMap.rTensor (Coop E) (Comodule.coact (R := R)
        (C := Coop E) (M := WithConv (Module.Dual R (Coop E)) ⊗[R] R) x))) e
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.compRight_apply, LinearMap.comp_apply,
      h, LinearMap.lTensor_rTensor_comm] at h'
    refine h'.trans ((i.antipodeComp_apply _).trans ?_)
    rw [Coop.val_mk, ← i.matrixCoefficient_corestrict]
    rw [LinearMap.comp_apply, Comodule.dual_coact]
    exact (Comodule.dualTensorHom_dualCoact_apply (R := R) (H := H) (M := E)
      (Comodule.freeCoopEquiv R E x) e).symm

/-- On elements, `corestrictFreeOneIso` is `Comodule.freeCoopEquiv`. -/
theorem corestrictFreeOneIso_hom_apply (i : E →ₗc[R] H)
    (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) :
    (corestrictFreeOneIso i).hom x = Comodule.freeCoopEquiv R E x :=
  (rfl)

end Iso

section Resolution

variable {R : Type u} [CommRing R] {H : Type w} [Semiring H] [HopfAlgebra R H]

/-- For coalgebra maps `i j : E j → H`, the dual of the product of the `E j`, regarded as an
`H`-comodule, is the direct sum of the duals of the `E j`. -/
noncomputable def dualCorestrictPiIso {J : Type} [Fintype J] [DecidableEq J]
    {E : J → Type v} [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] [∀ j, Coalgebra R (E j)]
    [∀ j, Module.Finite R (E j)] [∀ j, Module.Projective R (E j)] (i : ∀ j, E j →ₗc[R] H) :
    dualCorestrict (Pi.coalgHomDesc i) ≅ ⨁ fun j ↦ dualCorestrict (i j) :=
  letI (j : J) : Comodule R H (E j) := Comodule.Corestrict (i j)
  eqToIso (by rw [dualCorestrict, Comodule.corestrict_piCoalgHomDesc]) ≪≫ dualPiIso E

/-- **Left resolutions by duals of subcoalgebras.** Let `H` be a flat Hopf algebra with antipode
`S`, and let `i j : E j → H` be a finite family of maps from finite projective coalgebras, with
induced map `i` from their product to `H`, such that `S ∘ i` is injective. If `H` is commutative, it
suffices that `i` is injective (`CoalgHom.antipodeComp_injective`). Let `V` be a finite projective
`H`-comodule whose coaction takes values in `V ⊗ S(i(∏ E j))`. Then `V` has a left resolution, in
general infinite, whose terms are finite direct sums of duals of the comodules `E j`. -/
theorem exists_isLeftResolution_biproduct_dualCorestrict [Module.Flat R H] {J : Type} [Fintype J]
    [DecidableEq J] {E : J → Type v} [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)]
    [∀ j, Coalgebra R (E j)] [∀ j, Module.Finite R (E j)] [∀ j, Module.Projective R (E j)]
    (i : ∀ j, E j →ₗc[R] H) (hi : Function.Injective (Pi.coalgHomDesc i).antipodeComp)
    (V : FGComoduleCat.{u, w, max u v} R H) (hV : isProjective R H V)
    (h : ∀ v : V, Comodule.coact (R := R) (C := H) v ∈
      LinearMap.range ((Pi.coalgHomDesc i).antipodeComp.toLinearMap.lTensor V)) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u v} R H) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι) (d : ι → J),
        Nonempty (K.X n ≅ ⨁ fun x ↦ dualCorestrict (i (d x))) := by
  obtain ⟨K, ε, hε, hK⟩ := exists_isLeftResolution_biproduct_corestrict_freeOne
    (Pi.coalgHomDesc i).antipodeComp hi V hV h
  refine ⟨K, ε, hε, fun n ↦ ?_⟩
  obtain ⟨ι, _, ⟨e⟩⟩ := hK n
  exact ⟨Σ _ : ι, J, inferInstance, fun x ↦ x.2, ⟨e ≪≫ biproduct.mapIso (fun _ ↦
    corestrictFreeOneIso _ ≪≫ dualCorestrictPiIso i) ≪≫
      biproductBiproductIso _ fun _ j ↦ dualCorestrict (i j)⟩⟩

end Resolution

end FGComoduleCat

end TauCeti
