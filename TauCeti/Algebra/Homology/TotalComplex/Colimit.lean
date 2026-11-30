/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.Algebra.Homology.TotalComplex.Functor
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Colimits of double complexes and the half-plane acyclic assembly lemma

A cocone `s` over a diagram `G` of double complexes, all of which have total complexes, induces a
cocone of total complexes (`CategoryTheory.Limits.Cocone.totalComplex`). In degree `n` the total
complex is the coproduct of the terms on the antidiagonal `n`, and colimits commute with
coproducts, so totalization sends a cocone which is a colimit cocone in each bidegree to a colimit
cocone (`CategoryTheory.Limits.Cocone.isColimitTotalComplexOfEval`), for instance a colimit cocone
when the category has colimits of its shape (`CategoryTheory.Limits.IsColimit.totalComplex`).

This gives the acyclic assembly lemma for the direct-sum total complex of a half-plane double
complex indexed by `ℤ × ℤ` (`HomologicalComplex₂.acyclic_total_of_bounded`). Let the category be
abelian with exact sequential colimits, and let `K` have exact columns and, for every `n`, vanish
on the antidiagonal `n` in all large columns. Its truncations `σ^{≥ -m} K` to the columns
`≥ -m` have only finitely many nonzero terms on each antidiagonal, so their total complexes are
acyclic by the acyclic assembly lemma for finite antidiagonals
(`HomologicalComplex₂.acyclic_total_of_finite_antidiagonals`). The double complex `K` is the
colimit of these truncations (`CochainComplex.isColimitStupidTruncGESequenceCocone`), hence its
total complex is the colimit of their total complexes, and cohomology commutes with exact
sequential colimits. The same holds through the flip for exact rows and vanishing in all large
rows. The direction of the vanishing matters: the double complex with
`(K.X p).X (-p) = (K.X p).X (1 - p) = ℤ` for `p ≥ 0`, all other terms zero, joined by the
identities `(K.X p).X (-p) ⟶ (K.X p).X (1 - p)` and `(K.X p).X (-p) ⟶ (K.X (p + 1)).X (-p)`, has
exact columns and vanishes in all large negative columns, and the cohomology of its direct-sum
total complex in degree `1` is `ℤ`.

## Main definitions and results

* `CategoryTheory.Limits.Cocone.totalComplex`: the cocone of total complexes induced by a cocone
  of double complexes.
* `CategoryTheory.Limits.Cocone.isColimitTotalComplexOfEval`,
  `CategoryTheory.Limits.IsColimit.totalComplex`: totalization preserves colimits.
* `HomologicalComplex₂.acyclic_total_of_bounded`: the acyclic assembly lemma for the direct-sum
  total complex of a half-plane double complex.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Lemma 2.7.3, for double complexes of modules.
* The Stacks Project, Tag 0133 (Homological Algebra, Lemma 25.4), for finite antidiagonals.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Limits

variable {J C : Type*} [Category* J] [Category* C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  {G : J ⥤ HomologicalComplex₂ C c₁ c₂} [∀ j, (G.obj j).HasTotal c₁₂]

/-- The cocone of total complexes over `G.totalComplex c₁₂` induced by a cocone `s` of double
complexes whose point has a total complex: its legs are the maps of total complexes induced by the
legs of `s`. -/
@[expose, simps]
noncomputable def Cocone.totalComplex (s : Cocone G) [s.pt.HasTotal c₁₂] :
    Cocone (G.totalComplex c₁₂) where
  pt := s.pt.total c₁₂
  ι :=
    { app j := HomologicalComplex₂.total.map (L := s.pt) (s.ι.app j) c₁₂
      naturality _ _ f := (HomologicalComplex₂.total.map_comp _ _ c₁₂).symm.trans (by
        rw [s.w]
        exact (Category.comp_id _).symm) }

/-- Colimits commute with totalization: if a cocone `s` of double complexes is a colimit cocone
in each bidegree, the induced cocone of total complexes is a colimit cocone. In degree `n`, on the
summand `(i₁, i₂)` of the antidiagonal `n`, it is the colimit cocone of the terms `(i₁, i₂)`. -/
noncomputable def Cocone.isColimitTotalComplexOfEval (s : Cocone G) [s.pt.HasTotal c₁₂]
    (h : ∀ i₁ i₂, IsColimit ((HomologicalComplex.eval _ c₁ i₁ ⋙
      HomologicalComplex.eval C c₂ i₂).mapCocone s)) : IsColimit (s.totalComplex c₁₂) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦ by
    -- a compatible family of maps out of the degree `n` total complexes descends summand by
    -- summand
    let desc (T : C) (τ : ∀ j, ((G.obj j).total c₁₂).X n ⟶ T)
        (hτ : ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
          (HomologicalComplex₂.total.map (G.map f) c₁₂).f n ≫ τ j' = τ j) :
        (s.pt.total c₁₂).X n ⟶ T :=
      s.pt.totalDesc fun i₁ i₂ hi ↦ (h i₁ i₂).desc
        { pt := T
          ι :=
            { app j := (G.obj j).ιTotal c₁₂ i₁ i₂ n hi ≫ τ j
              naturality j j' f := by
                dsimp
                rw [Category.comp_id, ← hτ f, HomologicalComplex₂.ιTotal_map_assoc] } }
    have fac (T : C) (τ : ∀ j, ((G.obj j).total c₁₂).X n ⟶ T)
        (hτ : ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
          (HomologicalComplex₂.total.map (G.map f) c₁₂).f n ≫ τ j' = τ j) (j : J) :
        (HomologicalComplex₂.total.map (L := s.pt) (s.ι.app j) c₁₂).f n ≫ desc T τ hτ = τ j :=
      HomologicalComplex₂.total.hom_ext _ fun i₁ i₂ hi ↦ by
        rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ι_totalDesc]
        exact (h i₁ i₂).fac _ j
    have uniq (T : C) (τ : ∀ j, ((G.obj j).total c₁₂).X n ⟶ T)
        (hτ : ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
          (HomologicalComplex₂.total.map (G.map f) c₁₂).f n ≫ τ j' = τ j)
        (m : (s.pt.total c₁₂).X n ⟶ T)
        (hm : ∀ j, (HomologicalComplex₂.total.map (L := s.pt) (s.ι.app j) c₁₂).f n ≫ m = τ j) :
        m = desc T τ hτ :=
      HomologicalComplex₂.total.hom_ext _ fun i₁ i₂ hi ↦ (h i₁ i₂).hom_ext fun j ↦ by
        rw [HomologicalComplex₂.ι_totalDesc, (h i₁ i₂).fac]
        dsimp
        rw [← hm j, HomologicalComplex₂.ιTotal_map_assoc]
    exact
      { desc t := desc t.pt (fun j ↦ t.ι.app j) fun _ _ f ↦ t.w f
        fac t j := fac t.pt (fun j ↦ t.ι.app j) (fun _ _ f ↦ t.w f) j
        uniq t m hm := uniq t.pt (fun j ↦ t.ι.app j) (fun _ _ f ↦ t.w f) m hm }

/-- Totalization preserves colimits: the cocone of total complexes induced by a colimit cocone of
double complexes is a colimit cocone. -/
noncomputable def IsColimit.totalComplex [HasColimitsOfShape J C] {s : Cocone G}
    [s.pt.HasTotal c₁₂] (hs : IsColimit s) : IsColimit (s.totalComplex c₁₂) :=
  s.isColimitTotalComplexOfEval c₁₂ fun _ _ ↦ isColimitOfPreserves _ hs

end CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape ℕ C]
  [HasExactColimitsOfShape ℕ C]

/-- The acyclic assembly lemma for the direct-sum total complex of a double complex with exact
columns which, for every `n`, vanishes on the antidiagonal `n` in all large columns. -/
private lemma acyclic_total_of_bounded_of_columns
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p, (K.X p).Acyclic)
    (hb : ∀ n : ℤ, ∃ b : ℤ, ∀ p, b < p → IsZero ((K.X p).X (n - p))) :
    (K.total (ComplexShape.up ℤ)).Acyclic := by
  -- `K` is the colimit of its truncations `σ^{≥ -m} K`, which vanish in the columns `< -m` and
  -- agree with `K` in the columns `≥ -m`
  let G := CochainComplex.stupidTruncGESequence K
  have hG (m : ℕ) (p : ℤ) : IsZero ((G.obj m).X p) ∨ IsIso
      ((kernel.ι (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f p) := by
    by_cases hp : p ≤ -(m : ℤ) - 1
    · exact .inl (CochainComplex.isZero_kernel_πStupidTruncLE_X K _ hp)
    · exact .inr (CochainComplex.isIso_kernel_ι_πStupidTruncLE_f K _ (by omega))
  -- so the antidiagonal `n` of `σ^{≥ -m} K` is supported in the columns `[-m, b]`
  have hfin (m : ℕ) (n : ℤ) : {p : ℤ | ¬ IsZero (((G.obj m).X p).X (n - p))}.Finite := by
    obtain ⟨b, hb⟩ := hb n
    refine (Set.finite_Icc (-(m : ℤ)) b).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp
    by_cases hp' : p ≤ -(m : ℤ) - 1
    · exact absurd ((HomologicalComplex.eval C _ _).map_isZero
        (CochainComplex.isZero_kernel_πStupidTruncLE_X K _ hp')) hp
    · refine ⟨by omega, not_lt.1 fun hbp ↦ hp ?_⟩
      have := CochainComplex.isIso_kernel_ι_πStupidTruncLE_f K (-(m : ℤ) - 1) (i := p) (by omega)
      exact (hb p hbp).of_iso ((HomologicalComplex.eval C _ (n - p)).mapIso
        (asIso ((kernel.ι (K.πStupidTrunc
          (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f p)))
  have : ∀ m, HomologicalComplex₂.HasTotal (G.obj m) (ComplexShape.up ℤ) := fun m ↦
    hasTotal_of_finite_antidiagonals _ (hfin m)
  have : HomologicalComplex₂.HasTotal (CochainComplex.stupidTruncGESequenceCocone K).pt
      (ComplexShape.up ℤ) := inferInstanceAs (K.HasTotal _)
  have hc := (CochainComplex.isColimitStupidTruncGESequenceCocone K).totalComplex
    (ComplexShape.up ℤ)
  -- the total complexes of the truncations are acyclic, and cohomology commutes with their
  -- colimit
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) hc).hom_ext fun m ↦ ?_)
  refine (((acyclic_total_of_finite_antidiagonals _ (hfin m) (.inl fun p ↦ ?_)) n).isZero_homology
    ).eq_of_src _ _
  rcases hG m p with h | h
  · exact HomologicalComplex.acyclic_of_isZero _ h
  · exact fun q ↦ (hK p q).of_iso (asIso ((kernel.ι (K.πStupidTrunc
      (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f p)).symm

/-- **The acyclic assembly lemma for the direct-sum total complex of a half-plane double
complex.** In an abelian category with exact sequential colimits, let `K` be a double complex
indexed by `ℤ × ℤ` which has a direct-sum total complex. If all columns `K.X p` are exact and, for
every `n`, the terms `(K.X p).X (n - p)` vanish for all large `p`, or all rows `K.flip.X q` are
exact and, for every `n`, the terms `(K.X (n - q)).X q` vanish for all large `q`, then the total
complex of `K` is acyclic. -/
theorem acyclic_total_of_bounded
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)]
    (h : ((∀ p, (K.X p).Acyclic) ∧
          ∀ n : ℤ, ∃ b : ℤ, ∀ p, b < p → IsZero ((K.X p).X (n - p))) ∨
        ((∀ q, (K.flip.X q).Acyclic) ∧
          ∀ n : ℤ, ∃ b : ℤ, ∀ q, b < q → IsZero ((K.X (n - q)).X q))) :
    (K.total (ComplexShape.up ℤ)).Acyclic := by
  rcases h with ⟨hK, hb⟩ | ⟨hK, hb⟩
  · exact acyclic_total_of_bounded_of_columns K hK hb
  · -- The rows of `K` are the columns of `K.flip`, whose antidiagonals are those of `K`.
    have hflip := acyclic_total_of_bounded_of_columns K.flip hK hb
    exact fun n ↦ (hflip n).of_iso (K.totalFlipIso (ComplexShape.up ℤ))

end HomologicalComplex₂
