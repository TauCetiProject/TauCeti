/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Cycles
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Replacements of complexes by complexes with better terms

Let `D 0, D 1, …` be classes of objects of an abelian category such that every object of `D (n + 1)`
is a quotient of an object of `D 0`, and the kernel of every such quotient map lies in `D n`. For
instance, `D n` may consist of the objects of projective dimension `≤ n`. Then every complex with
terms in `D n` receives a quasi-isomorphism from a complex with terms in `D 0`
(`HomologicalComplex.exists_quasiIso_of_syzygies`), and the latter has only finitely many nonzero
terms if the former does. In particular, with enough projectives, every complex whose terms have
projective dimension `< d` receives a quasi-isomorphism from a complex with projective terms
(`HomologicalComplex.exists_quasiIso_of_hasProjectiveDimensionLT`). The complexes may have any
shape in which every index is both the source and the target of a relation, so they may be
unbounded in both directions or cyclic; no bound on the complex itself is needed.

The replacement is built by induction on `n`. Cover `X` by a degreewise epimorphism `π : Q ⟶ X` from
a complex `Q` with terms in `D 0` (`HomologicalComplex.exists_contractible_epi_f`). The terms of its
kernel `N` lie in `D n` if those of `X` lie in `D (n + 1)`, so by induction there is a
quasi-isomorphism `q : P ⟶ N` from a complex `P` with terms in `D 0`. The mapping cone of
`P ⟶ N ⟶ Q` again has terms in `D 0`, and maps to `X` by a quasi-isomorphism: it factors through the
mapping cone of `N ⟶ Q`, which computes the cokernel `X` of `N ⟶ Q`
(`CategoryTheory.ShortComplex.ShortExact.quasiIso_homotopyCofiberDesc`).

## Main results

* `HomologicalComplex.exists_quasiIso_of_syzygies`: replacement of a complex with terms in `D n` by
  one with terms in `D 0`.
* `HomologicalComplex.exists_quasiIso_of_hasProjectiveDimensionLT`: complexes with terms of
  bounded projective dimension have projective replacements.

## References

* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Section 3.
-/

public section

universe v u

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- If the terms of `X` are quotients of objects in a class `P` closed under finite direct sums,
then a complex with terms in `P` maps onto `X` in every degree. If `X` has only finitely many
nonzero terms, so does this complex. -/
private lemma exists_epi_f_of_forall_exists_epi (hc : ∀ i, ∃ j, c.Rel i j)
    (hc' : ∀ j, ∃ i, c.Rel i j) (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderBinaryProducts] [P.ContainsZero] (X : HomologicalComplex C c)
    (hX : ∀ i, ∃ (G : C) (p : G ⟶ X.X i), P G ∧ Epi p) :
    ∃ (Q : HomologicalComplex C c) (π : Q ⟶ X), (∀ i, P (Q.X i)) ∧ (∀ i, Epi (π.f i)) ∧
      ({i | ¬ IsZero (X.X i)}.Finite → {i | ¬ IsZero (Q.X i)}.Finite) := by
  -- cover the zero terms by zero objects
  have hX' (i : ι) : ∃ (G : C) (p : G ⟶ X.X i), P G ∧ Epi p ∧ (IsZero (X.X i) → IsZero G) := by
    by_cases hi : IsZero (X.X i)
    · exact ⟨X.X i, 𝟙 _, P.prop_of_isZero hi, inferInstance, fun h ↦ h⟩
    · obtain ⟨G, p, hG, hp⟩ := hX i
      exact ⟨G, p, hG, hp, fun h ↦ absurd h hi⟩
  choose G p hG hp hG₀ using hX'
  obtain ⟨Q, π, e, hπ, -⟩ := X.exists_contractible_epi_f hc hc' p
  refine ⟨Q, π, fun i ↦ P.prop_of_iso (e i).some.symm
    (P.prop_biprod_of_isClosedUnderBinaryProducts (hG i) (hG _)), hπ, fun hfin ↦ ?_⟩
  refine (hfin.union (hfin.image c.next)).subset fun i hi ↦ ?_
  obtain ⟨j, hij⟩ := hc' i
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  have h₂ : IsZero (X.X (c.prev i)) :=
    of_not_not fun h' ↦ h₂ ⟨_, h', by rw [c.prev_eq' hij, c.next_eq' hij]⟩
  exact hi (((biprod_isZero_iff _ _).mpr ⟨hG₀ _ (not_not.mp h₁), hG₀ _ h₂⟩).of_iso (e i).some)

/-- **Replacement by syzygies.** Let `D n`, for `n : ℕ`, be classes of objects of an abelian
category such that every object of `D (n + 1)` is a quotient of an object of `D 0`, and the kernel
of every epimorphism from an object of `D 0` to an object of `D (n + 1)` lies in `D n`. Then every
complex with terms in `D n` receives a quasi-isomorphism from a complex with terms in `D 0`, which
has only finitely many nonzero terms if the given complex does. Every index of the shape must be
both the source and the target of a relation. -/
theorem exists_quasiIso_of_syzygies (hc : ∀ i, ∃ j, c.Rel i j) (hc' : ∀ j, ∃ i, c.Rel i j)
    (D : ℕ → ObjectProperty C) [(D 0).IsClosedUnderIsomorphisms]
    [(D 0).IsClosedUnderBinaryProducts] [(D 0).ContainsZero]
    (hcover : ∀ n Y, D (n + 1) Y → ∃ (G : C) (p : G ⟶ Y), D 0 G ∧ Epi p)
    (hsyzygy : ∀ n (S : ShortComplex C), S.ShortExact → D 0 S.X₂ → D (n + 1) S.X₃ → D n S.X₁)
    (n : ℕ) (X : HomologicalComplex C c) (hX : ∀ i, D n (X.X i)) :
    ∃ (P : HomologicalComplex C c) (π : P ⟶ X), (∀ i, D 0 (P.X i)) ∧ QuasiIso π ∧
      ({i | ¬ IsZero (X.X i)}.Finite → {i | ¬ IsZero (P.X i)}.Finite) := by
  classical
  induction n generalizing X with
  | zero => exact ⟨X, 𝟙 X, hX, inferInstance, fun h ↦ h⟩
  | succ n ih =>
    obtain ⟨Q, π, hQ, hπ, hQ₀⟩ :=
      X.exists_epi_f_of_forall_exists_epi hc hc' (D 0) fun i ↦ hcover n _ (hX i)
    have : Epi π := epi_of_epi_f π hπ
    -- The short exact sequence `0 ⟶ ker π ⟶ Q ⟶ X ⟶ 0`.
    have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hS' := (shortExact_iff_degreewise_shortExact _).1 hS
    obtain ⟨P, q, hP, _, hP₀⟩ := ih (kernel π) fun i ↦ hsyzygy n _ (hS' i) (hQ i) (hX i)
    let α : Arrow.mk (q ≫ kernel.ι π) ⟶ Arrow.mk (kernel.ι π) := Arrow.homMk q (𝟙 Q) (by simp)
    have : QuasiIso α.left := by dsimp [α]; infer_instance
    have : QuasiIso α.right := by dsimp [α]; infer_instance
    have := homotopyCofiber.quasiIso_mapArrowHom _ _ hc' α
    have := hS.quasiIso_homotopyCofiberDesc hc'
    -- the terms of the mapping cone are direct sums of terms of `P` and `Q`
    have e (i j : ι) (hij : c.Rel i j) := homotopyCofiber.XIsoBiprod (q ≫ kernel.ι π) i j hij
    refine ⟨homotopyCofiber (q ≫ kernel.ι π), homotopyCofiber.mapArrowHom _ _ hc' α ≫
        homotopyCofiber.desc (kernel.ι π) π (Homotopy.ofEq (kernel.condition π)), fun i ↦ ?_,
      inferInstance, fun hfin ↦ ?_⟩
    · obtain ⟨j, hij⟩ := hc i
      exact (D 0).prop_of_iso (e i j hij).symm
        ((D 0).prop_biprod_of_isClosedUnderBinaryProducts (hP j) (hQ i))
    · have hN : {i | ¬ IsZero ((kernel π).X i)}.Finite := (hQ₀ hfin).subset fun i hi h ↦
        have := (hS' i).mono_f
        hi (h.of_mono ((kernel.ι π).f i))
      refine ((hQ₀ hfin).union ((hP₀ hN).image c.prev)).subset fun i hi ↦ ?_
      obtain ⟨j, hij⟩ := hc i
      by_contra h
      obtain ⟨h₁, h₂⟩ := not_or.mp h
      have h₂ : IsZero (P.X j) := of_not_not fun h' ↦ h₂ ⟨j, h', c.prev_eq' hij⟩
      exact hi (((biprod_isZero_iff _ _).mpr ⟨h₂, not_not.mp h₁⟩).of_iso (e i j hij))

/-- In an abelian category with enough projectives, a complex whose terms all have projective
dimension `< d` receives a quasi-isomorphism from a complex with projective terms. Every index of
the shape must be both the source and the target of a relation. -/
theorem exists_quasiIso_of_hasProjectiveDimensionLT [EnoughProjectives C]
    (hc : ∀ i, ∃ j, c.Rel i j) (hc' : ∀ j, ∃ i, c.Rel i j) (X : HomologicalComplex C c) (d : ℕ)
    (hd : ∀ i, HasProjectiveDimensionLT (X.X i) d) :
    ∃ (P : HomologicalComplex C c) (_ : ∀ i, Projective (P.X i)) (π : P ⟶ X), QuasiIso π := by
  let D (n : ℕ) : ObjectProperty C := fun Y ↦ HasProjectiveDimensionLT Y (n + 1)
  have hD : D 0 = isProjective C := by
    ext Y
    exact projective_iff_hasProjectiveDimensionLT_one.symm
  have : (D 0).IsClosedUnderIsomorphisms := hD ▸ inferInstance
  have : (D 0).IsClosedUnderBinaryProducts := hD ▸ inferInstance
  have : (D 0).ContainsZero := hD ▸ inferInstance
  obtain ⟨P, π, hP, hπ, -⟩ := X.exists_quasiIso_of_syzygies hc hc' D
    (fun n Y _ ↦ ⟨_, Projective.π Y, hD ▸ Projective.projective_over Y, inferInstance⟩)
    (fun n S hS h₂ h₃ ↦ hS.hasProjectiveDimensionLT_X₁ (n + 1)
      (@hasProjectiveDimensionLT_of_ge _ _ _ S.X₂ (0 + 1) (n + 1) (by lia) h₂) h₃) d
    fun i ↦ hasProjectiveDimensionLT_of_ge _ d (d + 1) (by lia)
  exact ⟨P, fun i ↦ hD.le _ (hP i), π, hπ⟩

end HomologicalComplex
