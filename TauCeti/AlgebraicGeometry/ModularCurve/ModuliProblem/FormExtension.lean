/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.EquationDifferential
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.WeaklyHolomorphicForm
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.DifferentialGluing

/-!
# Extending modular forms from a covering family of elliptic curves

Let `P` be a moduli problem on `Ell/R`. A form of weight `k` on `P` is a rule
`F(X, α) ∈ Γ(ω_X^{⊗k})` on all objects `X` of `Ell/R` with a level structure `α ∈ P(X)`,
compatible with all arrows. Let `W i` be a family of objects such that every `X` is covered, for the
fpqc topology on its base, by arrows from members of the family. Then a rule which is only given on
the `W i`, and is compatible with the arrows between them, extends uniquely to a form
(`weaklyHolomorphicForms.existsUnique_forall_apply_eq`).

This applies to the elliptic curves of Weierstrass equations over `R`-algebras, because every
elliptic curve has an equation locally on its base
(`weaklyHolomorphicForms.existsUnique_forall_weierstrass_apply_eq`). On such a curve the value of a
form is determined by its coefficient relative to the invariant differential of the equation.

Compatibility on overlaps does not need overlaps which are themselves given by equations: two
sections over an object `Z` agree as soon as they agree after pullback to all `W i` over `Z`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.existsUnique_forall_apply_eq`:
  extension from a covering family of objects.
* `ModuliProblem.weaklyHolomorphicForms.existsUnique_forall_weierstrass_apply_eq`: extension from
  the elliptic curves of Weierstrass equations.
* `ModuliProblem.weaklyHolomorphicForms.differentialPowerEquiv_symm_apply_eq_coefficient`: the
  coefficient relative to the invariant differential of a Weierstrass equation.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2 and Chapter 4.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms

variable {R : Type u} [CommRing R] {P : ModuliProblem (Spec (.of R))} {k : ℕ}

/-- **Extension from a covering family.** Let `W i` be objects of `Ell/R` such that the arrows from
the `W i` to any object `X` cover the base of `X` for the fpqc topology. A rule on the `W i` with
level structure which is compatible with the arrows between the `W i` is the restriction of a unique
form. -/
theorem existsUnique_forall_apply_eq {ι : Type*} (W : ι → EllObj (Spec (.of R)))
    (hW : ∀ X : EllObj (Spec (.of R)), Sieve.ofArrows (fun p : Σ i, W i ⟶ X ↦ (W p.1).base)
      (fun p ↦ p.2.base) ∈ Scheme.fpqcTopology X.base)
    (s : ∀ i, P.obj (op (W i)) → Γ((W i).differentialPower k, ⊤))
    (hs : ∀ i j (f : W i ⟶ W j) (α : P.obj (op (W j))),
      s i (P.map f.op α) = f.pullbackDifferentialPower k (s j α)) :
    ∃! F : P.weaklyHolomorphicForms k, ∀ i α, F (W i) α = s i α := by
  -- a section of `ω^{⊗k}` is determined by its pullbacks to the members of the family
  have hext {X : EllObj (Spec (.of R))} {t t' : Γ(X.differentialPower k, ⊤)}
      (h : ∀ i (f : W i ⟶ X),
        f.pullbackDifferentialPower k t = f.pullbackDifferentialPower k t') : t = t' :=
    EllObj.pullbackDifferentialPower_ext (fun p : Σ i, W i ⟶ X ↦ p.2) (hW X) fun p ↦ h p.1 p.2
  -- the value on `(X, α)` is glued from the sections given on the members mapping to `X`
  have hglue (X : EllObj (Spec (.of R))) (α : P.obj (op X)) :
      ∃! t : Γ(X.differentialPower k, ⊤), ∀ p : Σ i, W i ⟶ X,
        p.2.pullbackDifferentialPower k t = s p.1 (P.map p.2.op α) :=
    EllObj.existsUnique_pullbackDifferentialPower_eq _ (hW X) _ fun p q Z g g' hg ↦
      hext fun i f ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← EllObj.Hom.pullbackDifferentialPower_comp, ← EllObj.Hom.pullbackDifferentialPower_comp,
          ← hs, ← hs, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          Category.assoc, Category.assoc, hg]
  choose t ht _ using hglue
  refine ⟨⟨t, mem_iff.mpr fun X Y f α ↦ hext fun i g ↦ ?_⟩, fun i α ↦ ?_,
    fun F hF ↦ ext fun X α ↦ hext fun i f ↦ ?_⟩
  · rw [ht X _ ⟨i, g⟩, ← LinearMap.comp_apply, ← EllObj.Hom.pullbackDifferentialPower_comp,
      ht Y α ⟨i, g ≫ f⟩, op_comp, Functor.map_comp_apply]
  · simpa using ht (W i) α ⟨i, 𝟙 _⟩
  · rw [← apply_map, hF]
    exact (ht X α ⟨i, f⟩).symm

/-- **Extension from Weierstrass equations.** A rule which assigns a section of `ω^{⊗k}` to every
elliptic Weierstrass equation over an `R`-algebra, with a level structure on its elliptic curve, and
which is compatible with all arrows of `Ell/R` between such curves, is the restriction of a unique
form. -/
theorem existsUnique_forall_weierstrass_apply_eq
    (s : ∀ (A : CommAlgCat.{u} R) (W : WeierstrassCurve A) [W.IsElliptic],
      P.obj (op (W.toEllObjOver R)) → Γ((W.toEllObjOver R).differentialPower k, ⊤))
    (hs : ∀ (A A' : CommAlgCat.{u} R) (V : WeierstrassCurve A') (W : WeierstrassCurve A)
      [V.IsElliptic] [W.IsElliptic] (f : V.toEllObjOver R ⟶ W.toEllObjOver R)
      (α : P.obj (op (W.toEllObjOver R))),
      s A' V (P.map f.op α) = f.pullbackDifferentialPower k (s A W α)) :
    ∃! F : P.weaklyHolomorphicForms k,
      ∀ (A : CommAlgCat.{u} R) (W : WeierstrassCurve A) [W.IsElliptic]
        (α : P.obj (op (W.toEllObjOver R))), F (W.toEllObjOver R) α = s A W α := by
  let ι := Σ A : CommAlgCat.{u} R, {W : WeierstrassCurve A // W.IsElliptic}
  have hι (i : ι) : i.2.val.IsElliptic := i.2.property
  have key := existsUnique_forall_apply_eq (P := P) (k := k) (fun i : ι ↦ i.2.val.toEllObjOver R)
    (fun X ↦ ?_) (fun i : ι ↦ s i.1 i.2.val) (fun i j : ι ↦ hs j.1 i.1 i.2.val j.2.val)
  · exact (existsUnique_congr fun F ↦
      ⟨fun h A W hW ↦ h ⟨A, W, hW⟩, fun h (i : ι) ↦ h i.1 i.2.val⟩).mp key
  -- the charts of the curve of `X` cover its base, and each of them is an arrow from an equation
  refine Scheme.fpqcTopology.superset_covering ?_ X.curve.ofArrows_baseMap_mem_fpqcTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨c⟩
  obtain ⟨r, hr⟩ := Spec.map_surjective ((c.baseIso.inv ≫ c.baseMap) ≫ X.structureMap)
  let : Algebra R c.ring := r.hom.toAlgebra
  -- the structure morphism of the chart is only propositionally the one given by the algebra
  have h : ∀ b, b = (c.baseIso.inv ≫ c.baseMap) ≫ X.structureMap →
      ∃ f : EllObj.mk (Spec c.ring) b c.equation.toEllipticCurveGeom ⟶ X,
        f.base = c.baseIso.inv ≫ c.baseMap := by
    rintro _ rfl
    exact ⟨X.chartArrow c, X.chartArrow_base c⟩
  obtain ⟨f, hf⟩ := h (Spec.map (CommRingCat.ofHom (algebraMap R c.ring))) hr
  let i : ι := ⟨.of R c.ring, c.equation, inferInstance⟩
  have hc : c.baseMap = c.baseIso.hom ≫ f.base := by rw [hf, Iso.hom_inv_id_assoc]
  rw [hc]
  exact Sieve.downward_closed _
    (Sieve.ofArrows_mk _ _ (⟨i, f⟩ : Σ i : ι, i.2.val.toEllObjOver R ⟶ X)) _

/-- For the curve of an equation `W` over an `R`-algebra `A`, the coefficient of `F(W, α)` with
respect to `ω_W^{⊗k}`, as an element of `A`, is the coefficient of `F` relative to `ω_W`. -/
theorem differentialPowerEquiv_symm_apply_eq_coefficient (F : P.weaklyHolomorphicForms k)
    {A : Type u} [CommRing A] [Algebra R A]
    (W : WeierstrassCurve A) [W.IsElliptic] (α : P.obj (op (W.toEllObjOver R))) :
    (W.differentialPowerEquiv R k).symm (F (W.toEllObjOver R) α) =
      (Scheme.ΓSpecIso (.of A)).hom
        (coefficient F α W.nonvanishingLocus_invariantDifferential) := by
  rw [LinearEquiv.symm_apply_eq, WeierstrassCurve.differentialPowerEquiv_apply,
    Iso.hom_inv_id_apply, coefficient_smul_tensorPowSection]

end TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms
