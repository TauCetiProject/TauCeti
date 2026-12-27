/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The relative Γ–Spec hom equivalence over an affine scheme

Transporting the relative Γ–Spec adjunction along an affine base's spectrum isomorphism
identifies morphisms into a relative affine spectrum with algebra maps on global sections.

## Main declarations

* `AlgebraicGeometry.Scheme.overAffineHomEquivAlgHom`: the equivalence over an affine base scheme.
* `AlgebraicGeometry.schemePointsAlgΓEquiv`: over the base `Spec R`, maps from an arbitrary relative
  scheme to the spectrum of an `R`-algebra are algebra homomorphisms to its relative global
  sections.
* `AlgebraicGeometry.schemePointsAlgΓEquiv_precomp`: this is natural in the test scheme.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

universe schemeUniverse

namespace AlgebraicGeometry

/-- The relative global-section algebra over an affine base agrees with the algebra induced
by the original structure morphism. -/
private noncomputable def Scheme.overAffineΓIso {base : Scheme.{schemeUniverse}} [IsAffine base]
    (test : Over base) :
    letI := test.hom.appTop.hom.toAlgebra
    ((algΓ Γ(base, ⊤)).obj ((Over.map base.isoSpec.hom).obj test)).unop ≅
      CommAlgCat.of Γ(base, ⊤) Γ(test.left, ⊤) := by
  letI := test.hom.appTop.hom.toAlgebra
  refine CommAlgCat.isoMk (AlgEquiv.ofCommutes (e := RingEquiv.refl _) ?_)
  intro r
  -- The transported scalar action is the global section map composed with the inverse Γ–Spec
  -- comparison. Writing this composite exposes the cancellation of the two Γ–Spec maps.
  change (((Scheme.ΓSpecIso Γ(base, ⊤)).inv ≫
    (test.hom ≫ base.isoSpec.hom).appTop).hom) r = test.hom.appTop.hom r
  rw [Scheme.Hom.comp_appTop]
  simp only [Scheme.isoSpec, asIso_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]


/-- Relative Γ–Spec adjunction over an affine base, transported along its spectrum
isomorphism and read as algebra homomorphisms. -/
noncomputable def Scheme.overAffineHomEquivAlgHom
    {base : Scheme.{schemeUniverse}} [IsAffine base] (test : Over base)
    (A : CommAlgCat Γ(base, ⊤)) :
    letI := test.hom.appTop.hom.toAlgebra
    (test ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(base, ⊤) A)) ≫
      base.isoSpec.inv)) ≃ (A →ₐ[Γ(base, ⊤)] Γ(test.left, ⊤)) := by
  letI := test.hom.appTop.hom.toAlgebra
  let q := (Over.map base.isoSpec.hom).obj test
  let chart := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(base, ⊤) A)) ≫
    base.isoSpec.inv)
  let chartIso : (Over.map base.isoSpec.hom).obj chart ≅
      (algSpec Γ(base, ⊤)).obj (op A) :=
    Over.isoMk (Iso.refl _) (by
      -- The isomorphism has identity underlying scheme map. Its structural equation compares
      -- the affine spectrum map with the same map transported along the base isomorphism.
      change (𝟙 (Spec (CommRingCat.of A))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(base, ⊤) A)) = _
      rw [Category.id_comp]
      change _ = (Spec.map (CommRingCat.ofHom (algebraMap Γ(base, ⊤) A)) ≫
        base.isoSpec.inv) ≫ base.isoSpec.hom
      rw [Category.assoc, base.isoSpec.inv_hom_id]
      exact (Category.comp_id _).symm)
  exact (Over.mapIso base.isoSpec).fullyFaithfulFunctor.homEquiv |>.trans
    (Iso.homCongr (Iso.refl q) chartIso) |>.trans
    ((algΓAlgSpecAdjunction Γ(base, ⊤)).homEquiv q (op A)).symm |>.trans
    (opEquiv _ _) |>.trans
    (Iso.homCongr (Iso.refl A) (Scheme.overAffineΓIso test)) |>.trans
    (ConcreteCategory.homEquiv (C := CommAlgCat Γ(base, ⊤)))

/-- The relative hom equivalence sends a scheme morphism to its induced map on global
sections, with the canonical spectrum coordinate isomorphism. -/
@[simp]
theorem Scheme.overAffineHomEquivAlgHom_toRingHom
    {base : Scheme.{schemeUniverse}} [IsAffine base] (test : Over base)
    (A : CommAlgCat Γ(base, ⊤))
    (a : test ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(base, ⊤) A)) ≫
      base.isoSpec.inv)) :
    letI := test.hom.appTop.hom.toAlgebra
    (Scheme.overAffineHomEquivAlgHom test A a : A →+* Γ(test.left, ⊤)) =
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ a.left.appTop).hom := by
  -- The two over-category transports have identity left components. The inverse
  -- adjunction identifies the remaining algebra map with the displayed map on sections.
  unfold Scheme.overAffineHomEquivAlgHom Scheme.overAffineΓIso
  rfl

section SpecPoints

variable {R : Type schemeUniverse} [CommRing R]

private theorem algSpec_obj_eq_spec
    (H : Type schemeUniverse) [CommRing H] [Algebra R H] :
    (algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R H)) =
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) :=
  rfl

/-- Maps from an arbitrary scheme `T` over `Spec R` to the spectrum of an `R`-algebra `H` are the
algebra homomorphisms from `H` to the relative global sections of `T`. This is the relative
`Γ-Spec` adjunction. For a bialgebra `H` it is multiplicative for the convolution product, see
`TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv`. -/
noncomputable def schemePointsAlgΓEquiv
    (H : Type schemeUniverse) [CommRing H] [Algebra R H]
    (T : Over (Spec (CommRingCat.of R))) :
    (T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) ≃
      (H →ₐ[R] ((algΓ (CommRingCat.of R)).obj T).unop) := by
  let e₀ := (algΓAlgSpecAdjunction (CommRingCat.of R)).homEquiv T
    (Opposite.op (CommAlgCat.of R H))
  exact (Equiv.cast (congrArg (fun X ↦ T ⟶ X) (algSpec_obj_eq_spec H).symm)).trans
    (e₀.symm.trans
      ((opEquiv ((algΓ (CommRingCat.of R)).obj T) (Opposite.op (CommAlgCat.of R H))).trans
        (ConcreteCategory.homEquiv (C := CommAlgCat R))))

/-- The forward relative `Γ-Spec` comparison applies relative global sections to the morphism and
composes with the adjunction counit. -/
@[simp]
theorem schemePointsAlgΓEquiv_apply
    (H : Type schemeUniverse) [CommRing H] [Algebra R H]
    (T : Over (Spec (CommRingCat.of R)))
    (g : T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :
    schemePointsAlgΓEquiv H T g =
      ((algΓ (CommRingCat.of R)).map g ≫
        (algΓAlgSpecAdjunction (CommRingCat.of R)).counit.app
          (Opposite.op (CommAlgCat.of R H))).unop.hom := by
  unfold schemePointsAlgΓEquiv
  simp only [Equiv.trans_apply, Adjunction.homEquiv_counit]
  -- What remains is the `Equiv.cast` between two definitionally equal presentations of `Spec H`,
  -- `opEquiv`, which is `Quiver.Hom.unop`, and `ConcreteCategory.homEquiv`, which is
  -- `CommAlgCat.Hom.hom`.
  rfl

/-- The inverse relative `Γ-Spec` comparison is the adjunction unit followed by the map of spectra
of the algebra homomorphism. -/
@[simp]
theorem schemePointsAlgΓEquiv_symm_apply
    (H : Type schemeUniverse) [CommRing H] [Algebra R H]
    (T : Over (Spec (CommRingCat.of R)))
    (p : H →ₐ[R] ((algΓ (CommRingCat.of R)).obj T).unop) :
    (schemePointsAlgΓEquiv H T).symm p =
      (algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app T ≫
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom p).op := by
  rw [schemePointsAlgΓEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_trans_apply]
  -- The remaining `Equiv.cast` transports the relative-spectrum presentation, while `opEquiv` and
  -- `ConcreteCategory.homEquiv` reverse and bundle the algebra morphism. These wrappers are
  -- definitionally the displayed adjunction hom-equivalence application; there is no
  -- morphism-level rewrite for the cast through the composed equivalences.
  change ((algΓAlgSpecAdjunction (CommRingCat.of R)).homEquiv T
      (Opposite.op (CommAlgCat.of R H))) (CommAlgCat.ofHom p).op = _
  rw [Adjunction.homEquiv_unit]

/-- The comparison for algebras is natural in the test scheme. Precomposing a morphism on `T` by
`φ : S ⟶ T` postcomposes its algebra homomorphism with the induced map `Γ(T) ⟶ Γ(S)`. -/
theorem schemePointsAlgΓEquiv_precomp
    (H : Type schemeUniverse) [CommRing H] [Algebra R H]
    {S T : Over (Spec (CommRingCat.of R))} (φ : S ⟶ T)
    (g : T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :
    schemePointsAlgΓEquiv H S (φ ≫ g) =
      ((algΓ (CommRingCat.of R)).map φ).unop.hom.comp (schemePointsAlgΓEquiv H T g) := by
  rw [schemePointsAlgΓEquiv_apply, schemePointsAlgΓEquiv_apply, Functor.map_comp]
  -- Both sides are the composite of the same three algebra homomorphisms. `Category.assoc` does not
  -- rewrite here, because the middle object has the two presentations of `algSpec_obj_eq_spec`.
  congr 1

/-- **Rational points of a relative affine spectrum.** A section over `Spec R` of the spectrum of
an `R`-algebra `A`, a morphism from the monoidal unit `Spec R` of `Over (Spec R)`, is the spectrum
of an `R`-algebra homomorphism `A →ₐ[R] R`. -/
theorem exists_algHom_left_eq_specMap {A : Type schemeUniverse} [CommRing A] [Algebra R A]
    (g : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R))) :
    ∃ φ : A →ₐ[R] R, g.left = Spec.map (CommRingCat.ofHom (φ : A →+* R)) := by
  let ψ := Spec.preimage g.left
  have hψ : Spec.map ψ = g.left := Spec.map_preimage g.left
  have hw : CommRingCat.ofHom (algebraMap R A) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Spec.map_id]
    -- The structure morphism of `asOver` is the spectrum of the algebra map, and that of the
    -- monoidal unit is the identity.
    exact Over.w g
  exact ⟨{ ψ.hom with commutes' := fun r ↦ congrArg (fun f ↦ f.hom r) hw }, hψ.symm⟩

end SpecPoints

end AlgebraicGeometry
