/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.AlgebraicGeometry.Quotient.Affine
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Quotient.NormalExtension
import TauCeti.AlgebraicGeometry.Rigidity.SurjectiveBaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Descent of morphisms to a group scheme along a normal field extension

Let `L / K` be a normal extension of fields, finite or infinite and not necessarily separable, let
`X` be a quasi-compact quasi-separated scheme over `K` with `H⁰(X, 𝒪_X) = K`, for instance a proper
geometrically integral one, and let `G` be a group scheme over `K`. A morphism `f : X_L ⟶ G`
which is invariant under the automorphisms of `L / K`, and whose value at one rational point of `X`
is a rational point of `G`, comes from a unique `K`-morphism `X ⟶ G`
(`CategoryTheory.IsPullback.existsUnique_comp_left_eq_of_normal`).

For a purely inseparable extension there are no nontrivial automorphisms, and the statement says
that every morphism over `L` with a rational value descends; this is the purely inseparable case of
Chow's theorem when `X` and `G` are abelian varieties. For a Galois extension invariance is enough,
for morphisms to any scheme, by `AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_isInvariant`. For
an inseparable extension it is not enough: the constant morphism at an `L`-point of `G` fixed by the
automorphisms of `L / K` need not come from a `K`-point.

By faithfully flat descent, `f` descends if its pullbacks along the two projections
`X × Spec L ×_K Spec L ⟶ X_L` agree. As `L / K` is normal, the graphs of its automorphisms cover
`Spec L ×_K Spec L` (`TauCeti.AffineInvariantQuotient.iUnion_range_lift_specComap`), and over each
graph the two pullbacks agree because `f` is invariant. They also agree at the given point, so they
are equal by rigidity (`TauCeti.AlgebraicGeometry.eq_of_forall_pullback_map_eq_of_isIso_app`),
although `Spec L ×_K Spec L` is in general not reduced.

## References

* W.-L. Chow, *Abelian varieties over function fields*, Trans. Amer. Math. Soc. 78 (1955),
  253–275.
* B. Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), 37–108.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AffineInvariantQuotient
open scoped CategoryTheory.Obj

universe u

namespace CategoryTheory.IsPullback

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X G : Over (Spec (.of K))} [GrpObj G] {P : Scheme.{u}} {π : P ⟶ X.left}
  {s : P ⟶ Spec (.of L)} (hP : IsPullback π s X.hom (Spec.algebraMap K L))
  {σ : Gal(L/K) → (P ⟶ P)} (hσπ : ∀ g, σ g ≫ π = π)
  (hσs : ∀ g, σ g ≫ s = s ≫ specComap L Gal(L/K) g)

include hP hσπ hσs

/-- The two pullbacks of an invariant morphism `f : X_L ⟶ G` to `X × Spec L ×_K Spec L` agree if
the value of `f` at the rational point `x₀` of `X` is the rational point `y₀` of `G`. -/
private theorem comp_eq_comp_of_normal [Normal K L] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [IsIso X.hom.appTop] {f : P ⟶ G.left}
    (hf : f ≫ G.hom = π ≫ X.hom) (hfσ : ∀ g, σ g ≫ f = f)
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    {x₁ : Spec (.of L) ⟶ P} (hx₁π : x₁ ≫ π = Spec.algebraMap K L ≫ x₀.left) (hx₁s : x₁ ≫ s = 𝟙 _)
    (hx₁f : x₁ ≫ f = Spec.algebraMap K L ≫ y₀.left)
    {r : pullback (Spec.algebraMap K L) (Spec.algebraMap K L) ⟶ Spec (.of K)}
    (hr : pullback.fst _ _ ≫ Spec.algebraMap K L = r) (p₁ p₂ : pullback X.hom r ⟶ P)
    (hp₁π : p₁ ≫ π = pullback.fst _ _) (hp₁s : p₁ ≫ s = pullback.snd _ _ ≫ pullback.fst _ _)
    (hp₂π : p₂ ≫ π = pullback.fst _ _) (hp₂s : p₂ ≫ s = pullback.snd _ _ ≫ pullback.snd _ _) :
    p₁ ≫ f = p₂ ≫ f := by
  have hx₀ : x₀.left ≫ X.hom = 𝟙 (Spec (.of K)) := by
    simpa only [Over.tensorUnit_hom] using Over.w x₀
  let F (p : pullback X.hom r ⟶ P) (hp : p ≫ π = pullback.fst _ _) :
      (Over.pullback r).obj X ⟶ (Over.pullback r).obj G :=
    Over.homMk (pullback.lift (p ≫ f) (pullback.snd _ _) (by
      rw [Category.assoc, hf, reassoc_of% hp, pullback.condition]))
  suffices F p₁ hp₁π = F p₂ hp₂π by
    simpa [F] using congrArg (fun k ↦ k.left ≫ pullback.fst G.hom r) this
  let y : 𝟙_ (Over (pullback (Spec.algebraMap K L) (Spec.algebraMap K L))) ⟶
      (Over.pullback r).obj X := Over.homMk (pullback.lift (r ≫ x₀.left) (𝟙 _) (by simp [hx₀]))
  refine TauCeti.AlgebraicGeometry.eq_of_forall_pullback_map_eq_of_isIso_app _
    (iUnion_range_lift_specComap (K := K) (L := L)) (fun V ↦ ?_) y ?_ fun g ↦ ?_
  · exact TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop
      (.of_hasPullback X.hom r) V
  · -- Both composites are the pullback of `y₀`.
    have h₁ : y.left ≫ p₁ = pullback.fst _ _ ≫ x₁ :=
      hP.hom_ext (by simp [y, hp₁π, hx₁π, ← hr]) (by simp [y, hp₁s, hx₁s])
    have h₂ : y.left ≫ p₂ = pullback.snd _ _ ≫ x₁ :=
      hP.hom_ext (by simp [y, hp₂π, hx₁π, ← hr, pullback.condition_assoc])
        (by simp [y, hp₂s, hx₁s])
    refine Over.hom_ext_of_isPullback (IsPullback.of_hasPullback G.hom r) ?_
    simp [F, reassoc_of% h₁, reassoc_of% h₂, hx₁f, pullback.condition_assoc]
  · -- Over the graph of `g`, the two projections to `P` differ by `σ g`.
    rw [Over.pullback_map_eq_map_iff]
    have h : pullback.fst (pullback.snd X.hom r) (pullback.lift (𝟙 _)
        (specComap L Gal(L/K) g) (by simp)) ≫ p₂ = pullback.fst _ _ ≫ p₁ ≫ σ g := by
      refine hP.hom_ext (by simp [hp₁π, hp₂π, hσπ]) ?_
      simp [hp₂s, hσs, reassoc_of% hp₁s, pullback.condition_assoc]
    apply pullback.hom_ext
    · simp [F, reassoc_of% h, hfσ]
    · simp [F]

omit [GrpObj G] in
/-- An `L`-point of `P = X_L` over a rational point of `X` can be moved by an automorphism of
`L / K` to a section of `P ⟶ Spec L`. An invariant morphism has the same value there. -/
private theorem exists_section_of_normal [Normal K L] {f : P ⟶ G.left} (hfσ : ∀ g, σ g ≫ f = f)
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    {x₁ : Spec (.of L) ⟶ P} (hx₁π : x₁ ≫ π = Spec.algebraMap K L ≫ x₀.left)
    (hx₁f : x₁ ≫ f = Spec.algebraMap K L ≫ y₀.left) :
    ∃ x : Spec (.of L) ⟶ P, x ≫ π = Spec.algebraMap K L ≫ x₀.left ∧ x ≫ s = 𝟙 _ ∧
      x ≫ f = Spec.algebraMap K L ≫ y₀.left := by
  have hx₀ : x₀.left ≫ X.hom = 𝟙 (Spec (.of K)) := by
    simpa only [Over.tensorUnit_hom] using Over.w x₀
  obtain ⟨g, hg⟩ := exists_comp_specComap_eq_of_normal (K := K) (x₁ := x₁ ≫ s) (x₂ := 𝟙 _) (by
    rw [Category.assoc, ← hP.w, reassoc_of% hx₁π, hx₀, Category.id_comp, Category.comp_id])
  exact ⟨x₁ ≫ σ g, by rw [Category.assoc, hσπ, hx₁π],
    by rw [Category.assoc, hσs, ← Category.assoc, hg], by rw [Category.assoc, hfσ, hx₁f]⟩

/-- **Descent along a normal extension.** Let `X` be a quasi-compact quasi-separated scheme over
`K` with `H⁰(X, 𝒪_X) = K`, let `P = X_L` be its base change to a normal extension `L` of `K`, and
let `G` be a group scheme over `K`. A morphism `f : P ⟶ G` of schemes invariant under the base
changes `σ g` of the automorphisms of `L / K` comes from a unique `K`-morphism `X ⟶ G`, provided
that its value at the `L`-point `x₁` of `P` over some rational point `x₀` of `X` is a rational point
`y₀` of `G`. That `f` is a morphism over `K` need not be assumed. -/
theorem existsUnique_comp_left_eq_of_normal [Normal K L] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [IsIso X.hom.appTop] (f : P ⟶ G.left)
    (hfσ : ∀ g, σ g ≫ f = f)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ G)
    (x₁ : Spec (.of L) ⟶ P) (hx₁π : x₁ ≫ π = Spec.algebraMap K L ≫ x₀.left)
    (hx₁f : x₁ ≫ f = Spec.algebraMap K L ≫ y₀.left) :
    ∃! g : X ⟶ G, π ≫ g.left = f := by
  obtain ⟨x₁, hx₁π, hx₁s, hx₁f⟩ := exists_section_of_normal hP hσπ hσs hfσ hx₁π hx₁f
  -- As `X_L` has only constant functions, `f` is a morphism over `K` because `f x₁` is.
  have : IsIso s.appTop := TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop hP ⊤
  have hf : f ≫ G.hom = π ≫ X.hom := s.eq_of_section_comp_eq hx₁s (by
    rw [reassoc_of% hx₁f, reassoc_of% hx₁π]
    exact congrArg _ ((Over.w y₀).trans (Over.w x₀).symm))
  have := Scheme.effectiveEpi_of_isPullback_of_flat hP
  -- The kernel pair of `X_L ⟶ X` is the base change to `X` of that of `Spec L ⟶ Spec K`.
  let r := pullback.fst (Spec.algebraMap K L) (Spec.algebraMap K L) ≫ Spec.algebraMap K L
  let p₁ : pullback X.hom r ⟶ P := hP.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (by simp [r, pullback.condition])
  let p₂ : pullback X.hom r ⟶ P := hP.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
    (by simp [r, pullback.condition])
  have hp : IsKernelPair π p₁ p₂ := .of_isPullback (.of_hasPullback (Spec.algebraMap K L)) hP.flip
    (IsPullback.of_right' (.of_hasPullback X.hom r) hP).flip (hP.lift_snd _ _ _)
    ((hP.lift_fst _ _ _).trans (hP.lift_fst _ _ _).symm)
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair π hp f
    (comp_eq_comp_of_normal hP hσπ hσs hf hfσ hx₁π hx₁s hx₁f rfl p₁ p₂
      (hP.lift_fst _ _ _) (hP.lift_snd _ _ _) (hP.lift_fst _ _ _) (hP.lift_snd _ _ _))
  refine ⟨Over.homMk g ?_, hg, fun g' hg' ↦ Over.OverMorphism.ext ?_⟩
  · rw [← cancel_epi π, reassoc_of% hg, hf]
  · exact (cancel_epi π).mp (hg'.trans hg.symm)

end CategoryTheory.IsPullback
