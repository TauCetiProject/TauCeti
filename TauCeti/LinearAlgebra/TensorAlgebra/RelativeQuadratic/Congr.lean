/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic

/-!
# Maps of relative quadratic presentations

A map on the coefficient algebra and a compatible linear map on the generators induce
a homomorphism of quadratic algebras when they carry relations to relations. If both
maps are invertible and identify the relation spaces, the induced map is an equivalence.
The induced homomorphisms preserve identities and composition.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 06 (`06-direct-left-quadratic-dual.patch`,
Git tree `d66d6bb4e5d6d32f0975552067654e80128a4989`) and the archived
`RelativeChangeBase.lean` (final Git tree `6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.RelativeQuadraticAlgebra

section ChangeBase

variable {k : Type*} {S B V W : Type*} [CommRing k] [Ring S] [Ring B] [Algebra k S] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

variable (R : Relations k S V) (Q : Relations k B W)

section Map

variable (b : S →ₐ[k] B) (f : V →ₗ[k] W)
  (hl : ∀ (s : S) v, f (s • v) = b s • f v)
  (hr : ∀ (s : S) v, f (op s • v) = op (b s) • f v)
  (h : ∀ z ∈ R, BalancedTensorProduct.mapAlong b f f hr hl z ∈ Q)

/-- The map of quadratic quotients induced by maps on the base and the generators. -/
def mapAlong : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra Q := by
  let g := (ι Q).comp f
  let j := (base Q).comp b
  have gl (s : S) (v : V) : g (s • v) = j s * g v := by simp [g, hl, j]
  have gr (s : S) (v : V) : g (op s • v) = g v * j s := by simp [g, hr, j]
  apply lift R j g gl gr
  intro z hz
  have he :
      eval₂ j g gl gr =
        (eval₂ (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)).comp
          (BalancedTensorProduct.mapAlong b f f hr hl) :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [g]
  rw [he, LinearMap.comp_apply]
  exact eval₂_base_ι_eq_zero Q (h z hz)

/-- The induced homomorphism sends a coefficient to its image under the base map. -/
@[simp]
theorem mapAlong_base (s : S) : mapAlong R Q b f hl hr h (base R s) = base Q (b s) := by
  unfold mapAlong
  apply lift_base

/-- The induced homomorphism sends a generator to its image under the linear map. -/
@[simp]
theorem mapAlong_ι (v : V) : mapAlong R Q b f hl hr h (ι R v) = ι Q (f v) := by
  unfold mapAlong
  apply lift_ι

/-- The identity on coefficients and generators induces the identity on the quotient. -/
@[simp]
theorem mapAlong_id :
    mapAlong R R (AlgHom.id k S) LinearMap.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun z hz ↦ by
          simpa only [AlgHom.coe_id, BalancedTensorProduct.mapAlong_id,
            BalancedTensorProduct.map_id, LinearMap.id_apply] using hz) =
      AlgHom.id k (RelativeQuadraticAlgebra R) := by
  apply hom_ext R <;> intro x
  · exact mapAlong_base ..
  · exact mapAlong_ι ..

-- Substitute both maps before comparing the dependent proofs of relation preservation.
private theorem mapAlong_eq_id_of_eq {b : S →ₐ[k] S} {f : V →ₗ[k] V} {hl hr h}
    (hb : b = AlgHom.id k S) (hf : f = LinearMap.id) :
    mapAlong R R b f hl hr h = AlgHom.id k (RelativeQuadraticAlgebra R) := by
  subst b f
  exact mapAlong_id R

/-- Two successive changes of coefficients and generators induce the map of the composites.
Preservation of relations follows from preservation at each step. -/
theorem mapAlong_comp {T U : Type*} [Ring T] [Algebra k T]
    [AddCommGroup U] [Module k U] [Module T U] [Module Tᵐᵒᵖ U]
    [IsScalarTower k T U] [IsScalarTower k Tᵐᵒᵖ U] [SMulCommClass T Tᵐᵒᵖ U]
    (P : Relations k T U) (c : B →ₐ[k] T) (g : W →ₗ[k] U)
    (gl : ∀ (t : B) w, g (t • w) = c t • g w)
    (gr : ∀ (t : B) w, g (op t • w) = op (c t) • g w)
    (hg : ∀ z ∈ Q, BalancedTensorProduct.mapAlong c g g gr gl z ∈ P) :
    (mapAlong Q P c g gl gr hg).comp (mapAlong R Q b f hl hr h) =
      mapAlong R P (c.comp b) (g.comp f)
        (fun s v ↦ by simp only [LinearMap.comp_apply, hl, gl, AlgHom.comp_apply])
        (fun s v ↦ by simp only [LinearMap.comp_apply, hr, gr, AlgHom.comp_apply])
        (fun z hz ↦ by
          simpa only [AlgHom.coe_comp, BalancedTensorProduct.mapAlong_comp b c f f g g hr hl gr gl,
            LinearMap.comp_apply] using hg _ (h z hz)) := by
  apply hom_ext R <;> intro x
  · simp only [AlgHom.comp_apply, mapAlong_base]
  · simp only [AlgHom.comp_apply, mapAlong_ι, LinearMap.comp_apply]

end Map

variable (b : S ≃ₐ[k] B) (e : V ≃ₗ[k] W)
  (hl : ∀ (s : S) v, e (s • v) = b s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op (b s) • e v)
  (h : ∀ z, BalancedTensorProduct.congrAlong b.toEquiv e e hr hl z ∈ Q ↔ z ∈ R)

/-- A simultaneous isomorphism of the base and generators preserving the relations
identifies the two quadratic presentations. -/
def congrAlong : RelativeQuadraticAlgebra R ≃ₐ[k] RelativeQuadraticAlgebra Q := by
  let c := BalancedTensorProduct.congrAlong b.toEquiv e e hr hl
  have il (s : B) (w : W) : e.symm (s • w) = b.symm s • e.symm w :=
    e.injective (by simp [hl])
  have ir (s : B) (w : W) : e.symm (op s • w) = op (b.symm s) • e.symm w :=
    e.injective (by simp [hr])
  have hf (z) (hz : z ∈ R) :
      BalancedTensorProduct.mapAlong b.toAlgHom e.toLinearMap e.toLinearMap hr hl z ∈ Q :=
    (BalancedTensorProduct.congrAlong_apply b.toEquiv e e hr hl z) ▸ (h z).2 hz
  have he : BalancedTensorProduct.mapAlong b.symm.toAlgHom e.symm.toLinearMap
      e.symm.toLinearMap ir il = c.symm.toLinearMap :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [c]
  have hg (z) (hz : z ∈ Q) :
      BalancedTensorProduct.mapAlong b.symm.toAlgHom e.symm.toLinearMap
        e.symm.toLinearMap ir il z ∈ R := by
    rw [he, LinearEquiv.coe_toLinearMap]
    exact (h (c.symm z)).1 ((c.apply_symm_apply z).symm ▸ hz)
  apply AlgEquiv.ofAlgHom (mapAlong R Q b.toAlgHom e.toLinearMap hl hr hf)
    (mapAlong Q R b.symm.toAlgHom e.symm.toLinearMap il ir hg)
  · exact (mapAlong_comp Q R b.symm.toAlgHom e.symm.toLinearMap il ir hg
      Q b.toAlgHom e.toLinearMap hl hr hf).trans (mapAlong_eq_id_of_eq Q b.comp_symm e.comp_symm)
  · exact (mapAlong_comp R Q b.toAlgHom e.toLinearMap hl hr hf
      R b.symm.toAlgHom e.symm.toLinearMap il ir hg).trans
        (mapAlong_eq_id_of_eq R b.symm_comp e.symm_comp)

/-- The equivalence applies the specified algebra isomorphism to a coefficient. -/
@[simp]
theorem congrAlong_base (s : S) : congrAlong R Q b e hl hr h (base R s) = base Q (b s) := by
  unfold congrAlong
  apply mapAlong_base

/-- The equivalence applies the specified linear isomorphism to a generator. -/
@[simp]
theorem congrAlong_ι (v : V) : congrAlong R Q b e hl hr h (ι R v) = ι Q (e v) := by
  unfold congrAlong
  apply mapAlong_ι

/-- The inverse equivalence applies the inverse algebra isomorphism to a coefficient. -/
@[simp]
theorem congrAlong_symm_base (t : B) :
    (congrAlong R Q b e hl hr h).symm (base Q t) = base R (b.symm t) := by
  rw [AlgEquiv.symm_apply_eq, congrAlong_base, AlgEquiv.apply_symm_apply]

/-- The inverse equivalence applies the inverse change of generators. -/
@[simp]
theorem congrAlong_symm_ι (w : W) :
    (congrAlong R Q b e hl hr h).symm (ι Q w) = ι R (e.symm w) := by
  rw [AlgEquiv.symm_apply_eq, congrAlong_ι, LinearEquiv.apply_symm_apply]

end ChangeBase

universe v uS uV uW

variable {k : Type v} {S : Type uS} {V : Type uV} {W : Type uW}
  [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module S W] [Module Sᵐᵒᵖ W]
  [IsScalarTower k S W] [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]
  (R : Relations k S V) (Q : Relations k S W)

section Map

variable (f : V →ₗ[k] W) (hl : ∀ (s : S) v, f (s • v) = s • f v)
  (hr : ∀ (s : S) v, f (op s • v) = op s • f v)
  (h : ∀ z ∈ R, BalancedTensorProduct.map f f hr hl z ∈ Q)

/-- The quotient homomorphism induced by an equivariant change of generators. -/
def mapGenerators : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra Q :=
  mapAlong R Q (AlgHom.id k S) f hl hr fun z hz ↦ by
    simpa only [AlgHom.coe_id, BalancedTensorProduct.mapAlong_id] using h z hz

/-- The induced homomorphism fixes the specified copy of the base. -/
@[simp]
theorem mapGenerators_base (s : S) : mapGenerators R Q f hl hr h (base R s) = base Q s :=
  mapAlong_base ..

/-- The induced homomorphism applies the generator map to a degree-one class. -/
@[simp]
theorem mapGenerators_ι (v : V) : mapGenerators R Q f hl hr h (ι R v) = ι Q (f v) :=
  mapAlong_ι ..

end Map

variable (e : V ≃ₗ[k] W) (hl : ∀ (s : S) v, e (s • v) = s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op s • e v)
  (h : ∀ z, BalancedTensorProduct.congr e e hr hl z ∈ Q ↔ z ∈ R)

/-- A change of generators identifying the relation spaces induces an equivalence of
quadratic algebras under the base. -/
def congrGenerators : RelativeQuadraticAlgebra R ≃ₐ[k] RelativeQuadraticAlgebra Q := by
  refine congrAlong R Q (AlgEquiv.refl : S ≃ₐ[k] S) e hl hr fun z ↦ ?_
  have hb : (AlgEquiv.refl : S ≃ₐ[k] S).toEquiv = Equiv.refl S := rfl
  simpa only [hb, BalancedTensorProduct.congrAlong_refl] using h z

/-- The induced equivalence fixes the specified copy of the base. -/
@[simp]
theorem congrGenerators_base (s : S) : congrGenerators R Q e hl hr h (base R s) = base Q s := by
  unfold congrGenerators
  exact congrAlong_base ..

/-- The induced equivalence applies the change of generators to a degree-one class. -/
@[simp]
theorem congrGenerators_ι (v : V) : congrGenerators R Q e hl hr h (ι R v) = ι Q (e v) := by
  unfold congrGenerators
  exact congrAlong_ι ..

/-- The inverse change of generators fixes the base. -/
@[simp]
theorem congrGenerators_symm_base (s : S) :
    (congrGenerators R Q e hl hr h).symm (base Q s) = base R s := by
  rw [AlgEquiv.symm_apply_eq, congrGenerators_base]

/-- The inverse change of generators acts by the inverse linear equivalence in degree one. -/
@[simp]
theorem congrGenerators_symm_ι (w : W) :
    (congrGenerators R Q e hl hr h).symm (ι Q w) = ι R (e.symm w) := by
  rw [AlgEquiv.symm_apply_eq, congrGenerators_ι, LinearEquiv.apply_symm_apply]

end TauCeti.RelativeQuadraticAlgebra
