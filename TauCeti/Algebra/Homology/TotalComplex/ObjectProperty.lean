/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Shift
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

* `CategoryTheory.ObjectProperty.prop_totalComplex_of_shifted_columns` needs the property only
  on the shifted columns and closure under isomorphisms and extensions split in each degree at
  each object of the diagram.
* `CategoryTheory.ObjectProperty.prop_totalComplex`: the total complex of a diagram of double
  complexes with finitely many nonzero columns satisfying such a property satisfies it.
* `CategoryTheory.ObjectProperty.prop_total`: the same for a single double complex, for a
  property closed under shifts and extensions split in each degree and holding for the zero
  complex; closure under isomorphisms then follows.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.2, Lemma A.2.11.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

section Total

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
  (P : ObjectProperty (J ⥤ CochainComplex C ℤ)) [P.IsClosedUnderIsomorphisms]

/-- Suppose `P` is closed under isomorphisms and short exact extensions split in each degree
at each object of `J`. For a diagram supported on columns `[a, a + k]`, it suffices that each
column `p` in that interval satisfy `P` after shifting by `-p` for the total to satisfy `P`. -/
theorem prop_totalComplex_of_shifted_columns
    (he : ∀ {S : ShortComplex (J ⥤ CochainComplex C ℤ)}, S.ShortExact →
      (∀ j n, IsSplitMono ((S.f.app j).f n)) → P S.X₁ → P S.X₃ → P S.X₂)
    (k : ℕ) (a : ℤ) (F : J ⥤ HomologicalComplex₂ C (.up ℤ) (.up ℤ))
    (hF : ∀ j p, p < a ∨ a + k < p → IsZero ((F.obj j).X p))
    (hcol : ∀ p, a ≤ p → p ≤ a + k →
      P ((F ⋙ HomologicalComplex.eval _ _ p) ⋙ shiftFunctor _ (-p))) :
    P (@Functor.totalComplex _ _ _ _ _ _ _ _ _ (.up ℤ) _ _ _ F
      (fun j ↦ HomologicalComplex₂.hasTotal_of_isZero_X _ a (a + k) (hF j))) := by
  induction k generalizing a F with
  | zero =>
    have : ∀ j, (F.obj j).HasTotal (.up ℤ) := fun j ↦
      HomologicalComplex₂.hasTotal_of_isZero_X _ _ _ (hF j)
    exact P.prop_of_iso (F.shiftIsoTotalComplexOfIsZero a fun j p _ ↦ hF j p (by omega))
      (hcol a le_rfl (by omega))
  | succ k ih =>
    -- Split off the column `a` by the short exact sequence `σ^{≥ a + 1} F ⟶ F ⟶ σ^{≤ a} F`.
    let S : ShortComplex (J ⥤ HomologicalComplex₂ C (.up ℤ) (.up ℤ)) :=
      F.stupidTruncShortComplex a
    have h₁ : ∀ j p, p < a + 1 ∨ a + 1 + k < p → IsZero ((S.X₁.obj j).X p) := fun j p hp ↦ by
      dsimp only [S, Functor.stupidTruncShortComplex_X₁, Functor.comp_obj,
        ComplexShape.Embedding.stupidTruncFunctor_obj]
      exact CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero (F.obj j) (a + 1)
        (a + 1 + k) (fun q hq ↦ hF j q (by omega)) hp
    have h₃ : ∀ j p, p ≠ a → IsZero ((S.X₃.obj j).X p) := fun j p hp ↦ by
      dsimp only [S, Functor.stupidTruncShortComplex_X₃, Functor.comp_obj,
        ComplexShape.Embedding.stupidTruncFunctor_obj]
      exact CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero (F.obj j) a a
        (fun q hq ↦ hF j q (by omega)) (by omega)
    have : ∀ j, (S.X₁.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦
      HomologicalComplex₂.hasTotal_of_isZero_X _ (a + 1) (a + 1 + k) (h₁ j)
    have : ∀ j, (S.X₂.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦ by
      dsimp only [S, Functor.stupidTruncShortComplex_X₂]
      exact HomologicalComplex₂.hasTotal_of_isZero_X _ _ _ (hF j)
    have : ∀ j, (S.X₃.obj j).HasTotal (ComplexShape.up ℤ) := fun j ↦
      HomologicalComplex₂.hasTotal_of_isZero_X _ a a fun p hp ↦ h₃ j p (by omega)
    let σ (j : J) (p q : ℤ) : (((S.map ((evaluation J _).obj j)).map
        (HomologicalComplex.eval _ _ p)).map (HomologicalComplex.eval C _ q)).Splitting := by
      dsimp only [S, Functor.stupidTruncShortComplex_map_evaluation]
      exact (CochainComplex.stupidTruncShortComplexSplitting (F.obj j) a p).map _
    refine he (S.shortExact_totalComplex (.up ℤ) σ)
      (fun j n ↦ HomologicalComplex₂.isSplitMono_total_map_f (.up ℤ) (S.f.app j) n
        fun p q _ ↦ (σ j p q).isSplitMono_f)
      (ih (a + 1) S.X₁ h₁ ?_) (P.prop_of_iso (S.X₃.shiftIsoTotalComplexOfIsZero a h₃) ?_)
    · intro p hp hp'
      have : ∀ j, IsIso ((Functor.whiskerRight S.f (HomologicalComplex.eval _ _ p)).app j) :=
        fun j ↦ by
          dsimp [S]
          exact CochainComplex.isIso_ιStupidTrunc_embeddingUpIntGE_f (F.obj j) (a + 1) p hp
      have := NatIso.isIso_of_isIso_app (Functor.whiskerRight S.f (HomologicalComplex.eval _ _ p))
      exact P.prop_of_iso (Functor.isoWhiskerRight (asIso (Functor.whiskerRight S.f _)).symm _)
        (hcol p (by omega) (by omega))
    · have : ∀ j, IsIso ((Functor.whiskerRight S.g (HomologicalComplex.eval _ _ a)).app j) :=
        fun j ↦ by
          dsimp [S]
          exact (F.obj j).isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE a) (i := 0) (by simp)
      have := NatIso.isIso_of_isIso_app (Functor.whiskerRight S.g (HomologicalComplex.eval _ _ a))
      exact P.prop_of_iso (Functor.isoWhiskerRight (asIso (Functor.whiskerRight S.g _)) _)
        (hcol a le_rfl (by omega))

variable [P.ContainsZero] [P.IsClosedUnderExtensions]
  (hshift : ∀ F (n : ℤ), P F → P (F ⋙ shiftFunctor (CochainComplex C ℤ) n))
include hshift

/-- Let `P` be a property of diagrams of cochain complexes which is closed under isomorphisms and
extensions, holds for the zero diagram, and is preserved by the shifts. Let `F` be a diagram of
double complexes indexed by `ℤ × ℤ`, that is a sequence `⋯ ⟶ F_p ⟶ F_(p+1) ⟶ ⋯` of diagrams of
cochain complexes `F_p = (F -).X p` whose adjacent maps compose to zero, and suppose that
`F_p = 0` for `p ∉ [a, b]`. If every `F_p` with `a ≤ p ≤ b` satisfies `P`, then so does the
diagram of total complexes `j ↦ Tot (F j)`. -/
theorem prop_totalComplex
    (F : J ⥤ HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (a b : ℤ)
    (hF : ∀ j p, p < a ∨ b < p → IsZero ((F.obj j).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b → P (F ⋙ HomologicalComplex.eval _ _ p)) :
    P (@Functor.totalComplex _ _ _ _ _ _ _ _ _ (.up ℤ) _ _ _ F
      (fun j ↦ HomologicalComplex₂.hasTotal_of_isZero_X _ a b (hF j))) :=
  P.prop_totalComplex_of_shifted_columns (fun hS _ ↦ P.prop_X₂_of_shortExact hS)
    (b - a).toNat a F (fun j p hp ↦ hF j p (by omega)) fun p hp _ ↦
      hshift _ (-p) (if h : p ≤ b then hcol p hp h
        else P.prop_of_isZero (Functor.isZero _ fun j ↦ hF j p (by omega)))

end Total

section Single

variable {C : Type*} [Category* C] [Abelian C]

/-- Let `P` be a property of cochain complexes which is closed under shifts and extensions split
in each degree, and holds for the zero complex. If a double complex `K` has no nonzero columns
outside `[a, b]` and its columns `K.X p` with `a ≤ p ≤ b` satisfy `P`, then its total complex
satisfies `P`. -/
theorem prop_total (P : ObjectProperty (CochainComplex C ℤ)) [P.ContainsZero]
    [P.IsStableUnderShift ℤ]
    (he : ∀ {S : ShortComplex (CochainComplex C ℤ)}, S.ShortExact →
      (∀ n, IsSplitMono (S.f.f n)) → P S.X₁ → P S.X₃ → P S.X₂)
    (K : HomologicalComplex₂ C (.up ℤ) (.up ℤ)) [K.HasTotal (.up ℤ)] (a b : ℤ)
    (hK : ∀ p, p < a ∨ b < p → IsZero (K.X p)) (hcol : ∀ p, a ≤ p → p ≤ b → P (K.X p)) :
    P (K.total (.up ℤ)) := by
  -- `P` is closed under isomorphisms: `L'` is an extension of `L ≅ L'` by a zero complex.
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  have : P.IsClosedUnderIsomorphisms := ⟨fun {L L'} e hL ↦
    have : Mono (0 : Z ⟶ L') := ⟨fun _ _ _ ↦ hZ.eq_of_tgt _ _⟩
    he (S := .mk 0 e.inv zero_comp)
      { exact := (ShortComplex.exact_iff_mono _ rfl).mpr inferInstance }
      (fun n ↦ .mk' ⟨0, ((HomologicalComplex.eval _ _ n).map_isZero hZ).eq_of_src _ _⟩) hPZ hL⟩
  -- Apply the version for diagrams to the diagram with one object and value `K`.
  let j : Discrete PUnit.{1} := ⟨⟨⟩⟩
  let E := (evaluation _ (CochainComplex C ℤ)).obj j
  refine (P.inverseImage E).prop_totalComplex_of_shifted_columns
    (fun {S} hS hs h₁ h₃ ↦ he (hS.map_of_exact E) (hs j) h₁ h₃) (b - a).toNat a
    ((Functor.const _).obj K) (fun _ p hp ↦ hK p (by omega)) fun p hp _ ↦ ?_
  by_cases hpb : p ≤ b
  · exact P.le_shift (-p) _ (hcol p hp hpb)
  · exact P.prop_of_isZero ((shiftFunctor _ (-p)).map_isZero (hK p (by omega)))

end Single

end CategoryTheory.ObjectProperty
