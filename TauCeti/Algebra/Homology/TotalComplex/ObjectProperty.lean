/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.FunctorCategory.Shift
public import TauCeti.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Algebra.Homology.TotalComplex.Functor

/-!
# Total complexes of diagrams whose columns satisfy a property

Let `P` be a property of diagrams `J ⥤ CochainComplex C ℤ` of cochain complexes in an abelian
category which is closed under isomorphisms and extensions, holds for the zero diagram, and is
preserved by the shifts. If a diagram `F` of double complexes indexed by `ℤ × ℤ` has finitely many
nonzero columns `j ↦ (F j).X p`, all of them satisfying `P`, then its diagram of total complexes
satisfies `P` (`CategoryTheory.ObjectProperty.prop_totalComplex`).

The proof is an induction on the number of columns. The brutal truncations of `F` in its columns
give the short exact sequence `σ^{≥ a + 1} F ⟶ F ⟶ σ^{≤ a} F`
(`CategoryTheory.Functor.stupidTruncShortComplex`), split in each bidegree, hence a short exact
sequence of diagrams of total complexes (`CategoryTheory.ShortComplex.shortExact_totalComplex`).
The total complex of the last term, concentrated in the column `a`, is that column shifted by `-a`
(`CategoryTheory.Functor.shiftIsoTotalComplexOfIsZero`).

Preservation by all shifts follows from preservation by the shift by `1` and its converse
(`CategoryTheory.ObjectProperty.prop_comp_shiftFunctor`). For K-presheaves of cochain complexes,
this applies to homotopy K-sheaves (Pardon, Lemma A.2.11) and to K-presheaves satisfying only the
Mayer–Vietoris axiom.

## Main results

* `CategoryTheory.ObjectProperty.prop_totalComplex`: the total complex of a diagram of double
  complexes with finitely many nonzero columns satisfying such a property satisfies it.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.2, Lemma A.2.11.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

section Total

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
  (P : ObjectProperty (J ⥤ CochainComplex C ℤ)) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  [P.IsClosedUnderExtensions]
  (hshift : ∀ F (n : ℤ), P F → P (F ⋙ shiftFunctor (CochainComplex C ℤ) n))
include hshift

omit [P.ContainsZero] [P.IsClosedUnderExtensions] in
/-- A diagram of double complexes concentrated in the column `c`, which satisfies `P`, has a total
complex satisfying `P`: the column shifted by `-c`. -/
private theorem prop_totalComplex_of_isZero
    (F : J ⥤ HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [∀ j, (F.obj j).HasTotal (ComplexShape.up ℤ)] (c : ℤ)
    (hF : ∀ j p, p ≠ c → IsZero ((F.obj j).X p))
    (hc : P (F ⋙ HomologicalComplex.eval _ _ c)) :
    P (F.totalComplex (ComplexShape.up ℤ)) :=
  P.prop_of_iso (F.shiftIsoTotalComplexOfIsZero c hF) (hshift _ (-c) hc)

/-- `prop_totalComplex` for the columns `[a, a + k]`, by induction on `k`. -/
private theorem prop_totalComplex_aux (k : ℕ) :
    ∀ (a : ℤ) (F : J ⥤ HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
      [∀ j, (F.obj j).HasTotal (ComplexShape.up ℤ)],
      (∀ j p, p < a ∨ a + k < p → IsZero ((F.obj j).X p)) →
      (∀ p, P (F ⋙ HomologicalComplex.eval _ _ p)) →
      P (F.totalComplex (ComplexShape.up ℤ)) := by
  induction k with
  | zero =>
    intro a F _ hF hcol
    exact prop_totalComplex_of_isZero P hshift F a (fun j p hp ↦ hF j p (by omega)) (hcol a)
  | succ k ih =>
    intro a F _ hF hcol
    -- Split off the column `a` by the short exact sequence `σ^{≥ a + 1} F ⟶ F ⟶ σ^{≤ a} F`.
    set S : ShortComplex (J ⥤ HomologicalComplex₂ C (.up ℤ) (.up ℤ)) :=
      F.stupidTruncShortComplex a with hS
    -- `S.X₁.obj j`, `S.X₃.obj j` are truncations of `F.obj j` (`stupidTruncShortComplex_X₁`)
    have h₁ : ∀ j p, p < a + 1 ∨ a + 1 + k < p → IsZero ((S.X₁.obj j).X p) := fun j p hp ↦
      CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero (F.obj j) (a + 1)
        (a + 1 + k) (fun q hq ↦ hF j q (by omega)) hp
    have h₃ : ∀ j p, p ≠ a → IsZero ((S.X₃.obj j).X p) := fun j p hp ↦
      CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero (F.obj j) a a
        (fun q hq ↦ hF j q (by omega)) (by omega)
    have : ∀ j, (S.X₁.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦
      HomologicalComplex₂.hasTotal_of_isZero_X _ (a + 1) (a + 1 + k) (h₁ j)
    have : ∀ j, (S.X₂.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦
      inferInstanceAs ((F.obj j).HasTotal _)
    have : ∀ j, (S.X₃.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦
      HomologicalComplex₂.hasTotal_of_isZero_X _ a a fun p hp ↦ h₃ j p (by omega)
    -- The columns `p ≥ a + 1` of `σ^{≥ a + 1} F` are those of `F`, the others vanish.
    have hcol₁ (p : ℤ) : P (S.X₁ ⋙ HomologicalComplex.eval _ _ p) := by
      by_cases hp : a + 1 ≤ p
      · have : ∀ j, IsIso ((Functor.whiskerRight S.f (HomologicalComplex.eval _ _ p)).app j) :=
          fun j ↦ by
            dsimp [S]
            exact (F.obj j).isIso_ιStupidTrunc_f
              (ComplexShape.embeddingUpIntGE (a + 1)) (i := (p - (a + 1)).toNat) (by simp; omega)
        have := NatIso.isIso_of_isIso_app (Functor.whiskerRight S.f (HomologicalComplex.eval _ _ p))
        exact P.prop_of_iso (asIso (Functor.whiskerRight S.f _)).symm (hcol p)
      · exact P.prop_of_isZero (Functor.isZero _ fun j ↦ h₁ j p (by omega))
    -- The column `a` of `σ^{≤ a} F` is that of `F`.
    have hcol₃ : P (S.X₃ ⋙ HomologicalComplex.eval _ _ a) := by
      have : ∀ j, IsIso ((Functor.whiskerRight S.g (HomologicalComplex.eval _ _ a)).app j) :=
        fun j ↦ by
          dsimp [S]
          exact (F.obj j).isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE a) (i := 0) (by simp)
      have := NatIso.isIso_of_isIso_app (Functor.whiskerRight S.g (HomologicalComplex.eval _ _ a))
      exact P.prop_of_iso (asIso (Functor.whiskerRight S.g _)) (hcol a)
    refine P.prop_X₂_of_shortExact (S.shortExact_totalComplex (ComplexShape.up ℤ) fun j p q ↦ ?_)
      (ih (a + 1) S.X₁ h₁ hcol₁) (prop_totalComplex_of_isZero P hshift S.X₃ a h₃ hcol₃)
    rw [hS, Functor.stupidTruncShortComplex_map_evaluation]
    exact (CochainComplex.stupidTruncShortComplexSplitting (F.obj j) a p).map _

/-- Let `P` be a property of diagrams of cochain complexes which is closed under isomorphisms and
extensions, holds for the zero diagram, and is preserved by the shifts. Let `F` be a diagram of
double complexes indexed by `ℤ × ℤ`, that is a sequence `⋯ ⟶ F_p ⟶ F_(p+1) ⟶ ⋯` of diagrams of
cochain complexes `F_p = (F -).X p` whose adjacent maps compose to zero, and suppose that
`F_p = 0` for `p ∉ [a, b]`. If every `F_p` with `a ≤ p ≤ b` satisfies `P`, then so does the
diagram of total complexes `j ↦ Tot (F j)`. -/
theorem prop_totalComplex
    (F : J ⥤ HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [∀ j, (F.obj j).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ j p, p < a ∨ b < p → IsZero ((F.obj j).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b → P (F ⋙ HomologicalComplex.eval _ _ p)) :
    P (F.totalComplex (ComplexShape.up ℤ)) :=
  prop_totalComplex_aux P hshift (b - a).toNat a F (fun j p hp ↦ hF j p (by omega)) fun p ↦
    if hp : a ≤ p ∧ p ≤ b then hcol p hp.1 hp.2
    else P.prop_of_isZero (Functor.isZero _ fun j ↦ hF j p (by omega))

end Total

end CategoryTheory.ObjectProperty
