/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.CategoryTheory.ObjectProperty.Syzygy

/-!
# Projective cycles and contractible complexes

This file collects the facts about cycles of complexes that are needed to show that complexes of
projectives are homotopically projective in finite global dimension. The complexes may have any
shape, possibly unbounded in both directions or cyclic.

* The cycles of a contractible complex are retracts of its terms; so they are projective when
  the terms are. This only needs a preadditive category. (A contractible complex is acyclic,
  `Homotopy.acyclic`; conversely, an acyclic complex whose cycles are projective is contractible,
  `HomologicalComplex.Acyclic.nonempty_homotopy_id_zero_of_projective_cycles` in
  `TauCeti.Algebra.Homology.Split`.)
* In an abelian category, a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes with `X₃`
  exact at a degree `j` induces a short exact sequence of cycles in degree `j`. When the cycles
  of `X₂` in degree `j` have projective dimension `< n`, those of `X₁` do as soon as those of `X₃`
  have projective dimension `< n + 1`. In particular, when the cycles of `X₂` are projective,
  those of `X₁` are syzygies of those of `X₃`, and their projective dimension drops by one.
  Likewise, along an exact range of projectives the projective dimension of the cycles drops by
  one in each degree.
* With enough projectives, and when every index is both the source and the target of a relation
  of the shape, every complex receives a degreewise epimorphism from a contractible complex with
  projective terms, the mapping cone of the identity of a complex with zero differential made of
  projective presentations of the terms. More generally, any family of epimorphisms onto the terms
  extends to such a morphism from a contractible complex.

Iterating the last two points replaces an acyclic complex by acyclic complexes whose cycles have
smaller and smaller projective dimension, until the cycles are projective.

The same dimension shifting, along the syzygies `K.opcycles k` of an `ℕ`-indexed chain complex
`K` of projectives exact in positive degrees, such as a projective resolution, characterizes
projective dimension: an object `X` with a projective resolution `P` has projective dimension
`≤ n` exactly when the `n`-th syzygy `P.complex.opcycles n` is projective.

Dually, the cycle sequences `0 ⟶ Zʲ ⟶ Kʲ ⟶ Zʲ⁺¹ ⟶ 0` with projective middle terms show that the
cycles of a complex of projectives exact in degrees `j + 1, …, j + d` are `d`-th syzygies; in
particular they have no higher extensions into objects of injective dimension at most `d`
(`CategoryTheory.ObjectProperty.IsSyzygy.ext_eq_zero_of_hasInjectiveDimensionLE`).

## Main results

* `Homotopy.projective_cycles`: the cycles of a contractible complex of projectives are projective.
* `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_cycles_X₁`: dimension shifting
  for the cycles of a short exact sequence of complexes.
* `HomologicalComplex.exists_contractible_epi_f`: when every index is both the source and the
  target of a relation, epimorphisms `G i ⟶ L.X i` extend to a degreewise epimorphism onto `L` from
  a contractible complex with terms `G i ⊞ G (c.prev i)`.
* `HomologicalComplex.exists_projective_contractible_epi_f`: when every index is both the source
  and the target of a relation, every complex is the target of a degreewise epimorphism from a
  contractible complex with projective terms.
* `CochainComplex.hasProjectiveDimensionLT_cycles_of_add`: dimension shifting for the projective
  dimension of the cycles along an exact range of projectives.
* `CochainComplex.isSyzygy_cycles`: the cycles of an exact range of projectives are syzygies.
* `ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff`: dimension shifting along the
  syzygies `K.opcycles k` of a chain complex `K` of projectives exact in positive degrees.
* `CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLE_iff_projective_opcycles`: an
  object has projective dimension `≤ n` exactly when the `n`-th syzygy of a projective
  resolution is projective.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 4.1 (dimension shifting).
* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956,
  Chapter VI, Proposition 2.1, p. 110, for the syzygy characterization of projective dimension.
-/

public section

open CategoryTheory Limits Abelian

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

namespace Homotopy

variable [Preadditive C] {K : HomologicalComplex C c} (h : Homotopy (𝟙 K) 0)
include h

/-- In a contractible complex, the cycles in degree `j` are a retract of the term in degree `i`
for every relation `i → j`; in particular they are projective when that term is. -/
lemma projective_cycles {i j : ι} (hij : c.Rel i j) [K.HasHomology j] [Projective (K.X i)] :
    Projective (K.cycles j) :=
  Retract.projective (Y := K.X i) ⟨K.iCycles j ≫ h.hom j i, K.toCycles i j, by
    have H := h.comm j
    rw [prevD_eq _ hij] at H
    rw [← cancel_mono (K.iCycles j)]
    simpa [dNext] using congr(K.iCycles j ≫ $H).symm⟩

end Homotopy

variable [Abelian C]

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of complexes where `X₃` is exact at
the degree `j`. It gives a short exact sequence
`0 ⟶ Z(X₁) ⟶ Z(X₂) ⟶ Z(X₃) ⟶ 0` of cycles in degree `j`, so the cycles of `X₁` have projective
dimension `< n` when those of `X₂` have projective dimension `< n` and those of `X₃` have
projective dimension `< n + 1`. -/
lemma CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_cycles_X₁
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) {j : ι}
    (h₃ : S.X₃.ExactAt j) (n : ℕ) (h₂ : HasProjectiveDimensionLT (S.X₂.cycles j) n)
    (hZ : HasProjectiveDimensionLT (S.X₃.cycles j) (n + 1)) :
    HasProjectiveDimensionLT (S.X₁.cycles j) n := by
  have := hS.mono_f
  have : Epi (S.g.f (c.prev j)) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (c.prev j)).epi_g
  have := HomologicalComplex.epi_cyclesMap_of_exactAt S.g rfl h₃
  have hT : (ShortComplex.mk _ _ (by rw [← HomologicalComplex.cyclesMap_comp, S.zero,
      HomologicalComplex.cyclesMap_zero] : HomologicalComplex.cyclesMap S.f j ≫
        HomologicalComplex.cyclesMap S.g j = 0)).ShortExact :=
    { exact := HomologicalComplex.cycles_left_exact S hS.exact j }
  exact hT.hasProjectiveDimensionLT_X₁ n h₂ hZ

/-- Let `p i : G i ⟶ L.X i` be an epimorphism onto each term of a complex `L`. Then `L` is the
target of a morphism which is an epimorphism in every degree, from a contractible complex whose term
in degree `i` is `G i ⊞ G (c.prev i)`: the mapping cone of the identity of the complex with zero
differential whose term in degree `j` is `G i` for the relation `i → j`. Every index must be both
the source and the target of a relation of the shape. -/
theorem HomologicalComplex.exists_contractible_epi_f (hc : ∀ i, ∃ j, c.Rel i j)
    (hc' : ∀ j, ∃ i, c.Rel i j) (L : HomologicalComplex C c) {G : ι → C} (p : ∀ i, G i ⟶ L.X i)
    [∀ i, Epi (p i)] :
    ∃ (Q : HomologicalComplex C c) (π : Q ⟶ L), (∀ i, Nonempty (Q.X i ≅ G i ⊞ G (c.prev i))) ∧
      (∀ i, Epi (π.f i)) ∧ Nonempty (Homotopy (𝟙 Q) 0) := by
  classical
  let K : HomologicalComplex C c :=
    { X j := G (c.prev j)
      d _ _ := 0 }
  let h (j i : ι) (hij : c.Rel i j) : K.X j ⟶ L.X i :=
    p _ ≫ (L.XIsoOfEq (c.prev_eq' hij)).hom
  let hα : Homotopy (𝟙 K ≫ Homotopy.nullHomotopicMap' h) 0 :=
    (Homotopy.ofEq (Category.id_comp _)).trans (Homotopy.nullHomotopy' h)
  refine ⟨homotopyCofiber (𝟙 K), homotopyCofiber.desc _ _ hα, fun i ↦ ?_, fun i ↦ ?_,
    ⟨homotopyCofiber.homotopyToZeroOfId K hc'⟩⟩
  · obtain ⟨j, hij⟩ := hc i
    exact ⟨homotopyCofiber.XIsoBiprod (𝟙 K) i j hij ≪≫
      biprod.mapIso (eqToIso (congrArg G (c.prev_eq' hij))) (Iso.refl _)⟩
  · obtain ⟨j, hij⟩ := hc i
    -- On the summand `K.X j`, the morphism is the given epimorphism onto `L.X i`.
    refine epi_of_epi_fac (f := homotopyCofiber.inlX (𝟙 K) j i hij) (h := h j i hij) ?_
    simp [hα, h, dite_eq_left hij]

/-- In an abelian category with enough projectives, every complex is the target of a morphism
which is an epimorphism in every degree, from a contractible complex with projective terms. Every
index must be both the source and the target of a relation of the shape. -/
theorem HomologicalComplex.exists_projective_contractible_epi_f [EnoughProjectives C]
    (hc : ∀ i, ∃ j, c.Rel i j) (hc' : ∀ j, ∃ i, c.Rel i j) (L : HomologicalComplex C c) :
    ∃ (Q : HomologicalComplex C c) (π : Q ⟶ L), (∀ i, Projective (Q.X i)) ∧
      (∀ i, Epi (π.f i)) ∧ Nonempty (Homotopy (𝟙 Q) 0) := by
  obtain ⟨Q, π, e, hπ, h⟩ := L.exists_contractible_epi_f hc hc' fun i ↦ Projective.π (L.X i)
  exact ⟨Q, π, fun i ↦ .of_iso (e i).some.symm inferInstance, hπ, h⟩

/-- **Dimension shifting for the cycles**: if `K` has projective terms in degrees
`j, …, j + k - 1` and is exact in degrees `j + 1, …, j + k`, then the cycles of `K` in degree `j`
have projective dimension `< p + 1` whenever those in degree `j + k` have projective dimension
`< p + 1 + k`, along the short exact sequences `0 ⟶ Zⁱ ⟶ Kⁱ ⟶ Zⁱ⁺¹ ⟶ 0`. -/
theorem CochainComplex.hasProjectiveDimensionLT_cycles_of_add {K : CochainComplex C ℤ} (j : ℤ)
    (k : ℕ) (hproj : ∀ l : ℕ, l < k → Projective (K.X (j + l)))
    (hexact : ∀ l : ℕ, l < k → K.ExactAt (j + l + 1)) (p : ℕ)
    (h : HasProjectiveDimensionLT (K.cycles (j + k)) (p + 1 + k)) :
    HasProjectiveDimensionLT (K.cycles j) (p + 1) := by
  induction k generalizing j p with
  | zero => simpa using h
  | succ k ih =>
    have hj (l : ℕ) : j + 1 + (l : ℤ) = j + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    have : Projective (K.X j) := by simpa using hproj 0 (by lia)
    have hS := K.cyclesShortComplex_shortExact_of_iso (j := j + 1) rfl
      (by simpa using hexact 0 (by lia)) (Iso.refl _) (Iso.refl _)
    refine hS.hasProjectiveDimensionLT_X₁ (p + 1)
      (hasProjectiveDimensionLT_of_ge _ 1 (p + 1) (by lia)) ?_
    refine ih (j + 1) (fun l hl ↦ ?_) (fun l hl ↦ ?_) (p + 1) ?_
    · rw [hj]
      exact hproj (l + 1) (by lia)
    · rw [hj]
      exact hexact (l + 1) (by lia)
    · rw [hj, show p + 1 + 1 + k = p + 1 + (k + 1) by lia]
      exact h

/-- **Cycles of an exact range of projectives are syzygies**: if `K` has projective terms in
degrees `j, …, j + d - 1` and is exact in degrees `j + 1, …, j + d`, then `Zʲ` is a `d`-th syzygy
relative to the projective objects, along the short exact sequences `0 ⟶ Zˡ ⟶ Kˡ ⟶ Zˡ⁺¹ ⟶ 0`. -/
theorem CochainComplex.isSyzygy_cycles {K : CochainComplex C ℤ} (j : ℤ) (d : ℕ)
    (hproj : ∀ l : ℕ, l < d → Projective (K.X (j + l)))
    (hexact : ∀ l : ℕ, l < d → K.ExactAt (j + l + 1)) :
    (isProjective C).IsSyzygy d (K.cycles j) := by
  induction d generalizing j with
  | zero => exact ObjectProperty.isSyzygy_zero _ _
  | succ d ih =>
    have hj (l : ℕ) : j + 1 + (l : ℤ) = j + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    -- The short exact sequence `0 ⟶ Zʲ ⟶ Kʲ ⟶ Zʲ⁺¹ ⟶ 0`.
    refine ((isProjective C).isSyzygy_succ_iff d _).2 ⟨_,
      K.cyclesShortComplex_shortExact_of_iso rfl (by simpa using hexact 0 (by lia)) (Iso.refl _)
        (Iso.refl (K.cycles (j + 1))),
      ⟨Iso.refl _⟩, by simpa using hproj 0 (by lia), ih (j + 1) (fun l hl ↦ ?_) (fun l hl ↦ ?_)⟩
    · rw [hj]
      exact hproj (l + 1) (by lia)
    · rw [hj]
      exact hexact (l + 1) (by lia)

/-- **Dimension shifting along syzygies**: let `K` be a chain complex of projective objects which
is exact in every positive degree. Then its cokernel in degree `0`, `K.opcycles 0`, has projective
dimension `< i + k + 1` exactly when its `k`-th syzygy `K.opcycles k` has projective dimension
`< i + 1`, along the short exact sequences `0 ⟶ K.opcycles (l + 1) ⟶ K.X l ⟶ K.opcycles l ⟶ 0`. -/
theorem ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff {K : ChainComplex C ℕ}
    (hproj : ∀ l, Projective (K.X l)) (hexact : ∀ l, K.ExactAt (l + 1)) (i k : ℕ) :
    HasProjectiveDimensionLT (K.opcycles 0) (i + k + 1) ↔
      HasProjectiveDimensionLT (K.opcycles k) (i + 1) := by
  induction k generalizing i with
  -- `i + 0 + 1` is `i + 1` by definition of addition.
  | zero => exact Iff.rfl
  | succ k ih =>
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (k + 1) k rfl (hexact k)
    -- Shift the index so that the induction hypothesis applies with `i + 1` in place of `i`.
    have hidx : i + (k + 1) + 1 = i + 1 + k + 1 := by lia
    rw [hidx, ih (i + 1)]
    exact hS.hasProjectiveDimensionLT_X₃_iff i (hproj k)

/-- **Syzygy characterization of projective dimension**: for a projective resolution `P` of `X`,
the object `X` has projective dimension at most `n` exactly when the `n`-th syzygy
`P.complex.opcycles n` of `P` is projective. -/
theorem CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLE_iff_projective_opcycles
    {X : C} (P : ProjectiveResolution X) (n : ℕ) :
    HasProjectiveDimensionLE X n ↔ Projective (P.complex.opcycles n) := by
  -- The cokernel of the first differential of `P` is `X`.
  let e : P.complex.opcycles 0 ≅ X := IsColimit.coconePointUniqueUpToIso
    (P.complex.opcyclesIsCokernel 1 0 (by simp)) P.isColimitCokernelCofork
  -- Dimension shifting with `i = 0` and `k = n`, with its indices normalised.
  have hshift : HasProjectiveDimensionLT (P.complex.opcycles 0) (n + 1) ↔
      HasProjectiveDimensionLT (P.complex.opcycles n) 1 := by
    simpa using ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff P.projective
      P.complex_exactAt_succ 0 n
  rw [HasProjectiveDimensionLE, projective_iff_hasProjectiveDimensionLT_one, ← hshift]
  exact ⟨fun _ ↦ hasProjectiveDimensionLT_of_iso e.symm (n + 1),
    fun _ ↦ hasProjectiveDimensionLT_of_iso e (n + 1)⟩
