/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwoSidedTranslation
public import TauCeti.GroupTheory.TwistedConjClasses

/-!
# Regular functions invariant under twisted conjugation

Let `G = Spec H` be an affine group over a commutative semiring `k`, and let `σ` be an endomorphism
of `G`, given by a bialgebra endomorphism of `H`. A regular function `f` on `G` is a *twisted class
function* if `f(g x σ(g)⁻¹) = f(x)` for all points `g`, `x` of `G` with values in every commutative
`k`-algebra. The twisted class functions form the subalgebra `twistedClassFunctions σ` of `H`. For
the identity of `G` they are the class functions.

If `σ` is the automorphism by which an element `w` of a group `W` acts on `G`, then
`g (x, w) g⁻¹ = (g x σ(g)⁻¹, w)` in `G ⋊ W`. So the twisted class functions are the regular
functions on the component `G × {w}` that are invariant under conjugation by `G`. For the dual group
`G` of an unramified reductive group over a local field and a Frobenius element `w`, these are the
invariant functions on the Frobenius component of the L-group.

## Main definitions

* `TauCeti.HopfAlgebra.twistedClassFunctions`: the subalgebra of twisted class functions.
* `TauCeti.HopfAlgebra.twistedClassFunctionsMap`: the map of twisted class functions induced by a
  homomorphism of groups that commutes with the endomorphisms.

## Main results

* `TauCeti.HopfAlgebra.mem_twistedClassFunctions_iff_forall`: the description by points;
  `TauCeti.HopfAlgebra.mem_twistedClassFunctions_iff_forall_commRing` restricts to commutative rings
  when `H` is a ring.
* `TauCeti.HopfAlgebra.twistedClassFunctions_id`: for `σ = 1` these are the class functions.
* `TauCeti.HopfAlgebra.apply_eq_self_of_mem_twistedClassFunctions`: a twisted class function is
  invariant under `σ`.
* `TauCeti.HopfAlgebra.apply_eq_of_twistedConjClasses_mk_eq`: twisted class functions are constant
  on the twisted conjugacy classes of points.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

universe u v w

variable {k : Type u} [CommSemiring k]

section Basic

variable {H : Type v} [CommSemiring H] [_root_.HopfAlgebra k H] (σ : H →ₐc[k] H)

/-- The algebra of **twisted class functions** of an affine group `G = Spec H` for an endomorphism
`σ` of `G`: the functions `f` with `f(g x σ(g)⁻¹) = f(x)`
(`TauCeti.HopfAlgebra.mem_twistedClassFunctions_iff_forall`). It is the equalizer of the coordinate
map of the action `(x, g) ↦ g⁻¹ x σ(g)` and of `f ↦ f ⊗ 1`. -/
noncomputable def twistedClassFunctions : Subalgebra k H :=
  AlgHom.equalizer (BialgHom.twoSidedTranslationCoactAlgHom (.id k H) σ)
    Algebra.TensorProduct.includeLeft

variable {σ}

/-- A function is a twisted class function exactly when the coordinate map of twisted conjugation
sends it to `f ⊗ 1`. -/
theorem mem_twistedClassFunctions_iff {f : H} : f ∈ twistedClassFunctions σ ↔
    BialgHom.twoSidedTranslationCoactAlgHom (.id k H) σ f = f ⊗ₜ[k] 1 :=
  AlgHom.mem_equalizer _ _ f

/-- A twisted class function takes the same value at `g * x * σ(g)⁻¹` and at `x`, for points `g` and
`x` with values in any commutative `k`-algebra. -/
theorem apply_mul_mul_inv_of_mem_twistedClassFunctions {f : H} (hf : f ∈ twistedClassFunctions σ)
    {A : Type w} [CommSemiring A] [Algebra k A] (g x : WithConv (H →ₐ[k] A)) :
    (g * x * (σ.mapDomain g)⁻¹).ofConv f = x.ofConv f := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, map_inv, inv_inv] using
    BialgHom.apply_eq_of_twoSidedTranslationCoactAlgHom_eq_tmul_one (.id k H) σ
      (mem_twistedClassFunctions_iff.mp hf) x g⁻¹

/-- **Twisted class functions are the functions invariant under twisted conjugation.** An element
`f` is a twisted class function exactly when `f(g * x * σ(g)⁻¹) = f(x)` for all points `g` and `x`
with values in every commutative `k`-algebra. Algebras in the universe of `H` suffice. -/
theorem mem_twistedClassFunctions_iff_forall {f : H} :
    f ∈ twistedClassFunctions σ ↔ ∀ (A : Type v) [CommSemiring A] [Algebra k A]
      (g x : WithConv (H →ₐ[k] A)), (g * x * (σ.mapDomain g)⁻¹).ofConv f = x.ofConv f := by
  refine ⟨fun hf _ _ _ g x ↦ apply_mul_mul_inv_of_mem_twistedClassFunctions hf g x, fun h ↦ ?_⟩
  refine mem_twistedClassFunctions_iff.mpr
    ((BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff _ _).mpr fun A _ _ x g ↦ ?_)
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, map_inv, inv_inv] using h A g⁻¹ x

variable (k H) in
/-- For the identity endomorphism the twisted class functions are the class functions. -/
@[simp]
theorem twistedClassFunctions_id : twistedClassFunctions (.id k H) = classFunctions k H :=
  SetLike.ext fun f ↦ by
    simp only [mem_twistedClassFunctions_iff_forall, mem_classFunctions_iff_forall,
      BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- **Twisted class functions are invariant under the endomorphism.** The point `σ(x)` is the
twisted conjugate `x⁻¹ * x * σ(x⁻¹)⁻¹` of `x`. In `G ⋊ W` this is conjugation by `w`. -/
theorem apply_eq_self_of_mem_twistedClassFunctions {f : H} (hf : f ∈ twistedClassFunctions σ) :
    σ f = f := by
  have h := apply_mul_mul_inv_of_mem_twistedClassFunctions hf
    (toConv (AlgHom.id k H))⁻¹ (toConv (AlgHom.id k H))
  rwa [inv_mul_cancel, one_mul, map_inv, inv_inv, BialgHom.mapDomain_apply_apply] at h

/-- Twisted class functions are constant on the twisted conjugacy classes of points. -/
theorem apply_eq_of_twistedConjClasses_mk_eq {f : H} (hf : f ∈ twistedClassFunctions σ)
    {A : Type w} [CommSemiring A] [Algebra k A] {x y : WithConv (H →ₐ[k] A)}
    (h : MonoidHom.TwistedConjClasses.mk σ.mapDomain x = .mk σ.mapDomain y) :
    x.ofConv f = y.ofConv f := by
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp h
  exact apply_mul_mul_inv_of_mem_twistedClassFunctions hf g y

end Basic

section Ring

variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] {σ : H →ₐc[k] H}

/-- When `H` is a ring, points with values in commutative rings suffice to detect the twisted class
functions. -/
theorem mem_twistedClassFunctions_iff_forall_commRing {f : H} :
    f ∈ twistedClassFunctions σ ↔ ∀ (A : Type v) [CommRing A] [Algebra k A]
      (g x : WithConv (H →ₐ[k] A)), (g * x * (σ.mapDomain g)⁻¹).ofConv f = x.ofConv f := by
  refine ⟨fun hf _ _ _ g x ↦ apply_mul_mul_inv_of_mem_twistedClassFunctions hf g x, fun h ↦ ?_⟩
  -- The two universal points take values in the ring `H ⊗ H`.
  have hu := h (H ⊗[k] H) (toConv Algebra.TensorProduct.includeRight)⁻¹
    (toConv Algebra.TensorProduct.includeLeft)
  rw [mem_twistedClassFunctions_iff,
    ← ofConv_toConv (BialgHom.twoSidedTranslationCoactAlgHom (.id k H) σ),
    BialgHom.toConv_twoSidedTranslationCoactAlgHom]
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, map_inv, inv_inv, ofConv_toConv,
    Algebra.TensorProduct.includeLeft_apply] using hu

end Ring

section Map

variable {H₁ : Type v} {H₂ : Type w} {H₃ : Type*} [CommSemiring H₁] [CommSemiring H₂]
  [CommSemiring H₃] [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂] [_root_.HopfAlgebra k H₃]
  {σ₁ : H₁ →ₐc[k] H₁} {σ₂ : H₂ →ₐc[k] H₂} {σ₃ : H₃ →ₐc[k] H₃}

/-- A homomorphism of groups that commutes with the endomorphisms pulls twisted class functions back
to twisted class functions. -/
theorem map_mem_twistedClassFunctions (φ : H₁ →ₐc[k] H₂) (h : φ.comp σ₁ = σ₂.comp φ) {f : H₁}
    (hf : f ∈ twistedClassFunctions σ₁) : φ f ∈ twistedClassFunctions σ₂ := by
  refine mem_twistedClassFunctions_iff_forall.mpr fun A _ _ g x ↦ ?_
  have hg : σ₁.mapDomain (φ.mapDomain g) = φ.mapDomain (σ₂.mapDomain g) := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
  rw [← BialgHom.mapDomain_apply_apply, ← BialgHom.mapDomain_apply_apply, map_mul, map_mul, map_inv,
    ← hg, apply_mul_mul_inv_of_mem_twistedClassFunctions hf]

/-- The algebra map of twisted class functions induced by a homomorphism of groups that commutes
with the endomorphisms. -/
noncomputable def twistedClassFunctionsMap (φ : H₁ →ₐc[k] H₂) (h : φ.comp σ₁ = σ₂.comp φ) :
    twistedClassFunctions σ₁ →ₐ[k] twistedClassFunctions σ₂ :=
  ((φ : H₁ →ₐ[k] H₂).comp (twistedClassFunctions σ₁).val).codRestrict _
    fun f ↦ map_mem_twistedClassFunctions φ h f.property

@[simp]
theorem coe_twistedClassFunctionsMap (φ : H₁ →ₐc[k] H₂) (h : φ.comp σ₁ = σ₂.comp φ)
    (f : twistedClassFunctions σ₁) : (twistedClassFunctionsMap φ h f : H₂) = φ f :=
  (rfl)

@[simp]
theorem twistedClassFunctionsMap_id (h : (BialgHom.id k H₁).comp σ₁ = σ₁.comp (.id k H₁)) :
    twistedClassFunctionsMap (.id k H₁) h = AlgHom.id k (twistedClassFunctions σ₁) :=
  AlgHom.ext fun _ ↦ Subtype.ext (coe_twistedClassFunctionsMap _ _ _)

theorem twistedClassFunctionsMap_comp (ψ : H₂ →ₐc[k] H₃) (φ : H₁ →ₐc[k] H₂)
    (hψ : ψ.comp σ₂ = σ₃.comp ψ) (hφ : φ.comp σ₁ = σ₂.comp φ)
    (h : (ψ.comp φ).comp σ₁ = σ₃.comp (ψ.comp φ)) :
    twistedClassFunctionsMap (ψ.comp φ) h =
      (twistedClassFunctionsMap ψ hψ).comp (twistedClassFunctionsMap φ hφ) :=
  AlgHom.ext fun _ ↦ Subtype.ext (coe_twistedClassFunctionsMap _ _ _)

end Map

end HopfAlgebra

end TauCeti
