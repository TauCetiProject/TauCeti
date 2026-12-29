/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Replacements of complexes by complexes with better terms

Let `D 0, D 1, …` be classes of objects of an abelian category such that every object of `D (n + 1)`
is a quotient of an object of `D 0`, and the kernel of every such quotient map lies in `D n`. Let
`D 0` contain zero and be closed under isomorphisms and finite direct sums. For instance, `D n` may
consist of the objects of projective dimension `≤ n`, if there are enough projectives. Then every
complex with terms in `D n` receives a quasi-isomorphism from a complex with terms in `D 0`
(`HomologicalComplex.exists_quasiIso_of_syzygies`), and the latter has only finitely many nonzero
terms if the former does. The complexes may have any shape in which every index is both the source
and the target of a relation, so they may be unbounded in both directions or cyclic; no bound on the
complex itself is needed.

The replacement is built by induction on `n`. Cover `X` by a degreewise epimorphism `π : Q ⟶ X` from
a complex `Q` with terms in `D 0` (`HomologicalComplex.exists_contractible_epi_f`). The terms of its
kernel `N` lie in `D n` if those of `X` lie in `D (n + 1)`, so by induction there is a
quasi-isomorphism `q : P ⟶ N` from a complex `P` with terms in `D 0`. The mapping cone of
`P ⟶ N ⟶ Q` again has terms in `D 0`, and maps to `X` by a quasi-isomorphism: it factors through the
mapping cone of `N ⟶ Q`, which computes the cokernel `X` of `N ⟶ Q`
(`CategoryTheory.ShortComplex.ShortExact.quasiIso_homotopyCofiberDesc`).

## Main results

* `HomologicalComplex.exists_contractible_epi_f`: when every index is both the source and the
  target of a relation, epimorphisms `G i ⟶ L.X i` extend to a degreewise epimorphism onto `L` from
  a contractible complex with terms `G i ⊞ G (c.prev i)`.
* `HomologicalComplex.exists_quasiIso_of_syzygies`: replacement of a complex with terms in `D n` by
  one with terms in `D 0`.

## References

* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Section 3.
-/

public section

universe v u

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- Let `p i : G i ⟶ L.X i` be an epimorphism onto each term of a complex `L`. Then `L` is the
target of a morphism which is an epimorphism in every degree, from a contractible complex whose term
in degree `i` is `G i ⊞ G (c.prev i)`: the mapping cone of the identity of the complex with zero
differential whose term in degree `j` is `G i` for the relation `i → j`. Every index must be both
the source and the target of a relation of the shape. -/
theorem exists_contractible_epi_f (hc : ∀ i, ∃ j, c.Rel i j)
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

/-- If each `X i` is isomorphic to `A i ⊞ B i`, and only finitely many of the `A i` and of the `B i`
are nonzero, then only finitely many of the `X i` are nonzero. -/
private lemma finite_setOf_not_isZero_of_iso_biprod {X A B : ι → C}
    (e : ∀ i, Nonempty (X i ≅ A i ⊞ B i)) (hA : {i | ¬ IsZero (A i)}.Finite)
    (hB : {i | ¬ IsZero (B i)}.Finite) : {i | ¬ IsZero (X i)}.Finite :=
  (hA.union hB).subset fun i hi ↦ not_and_or.mp fun h ↦
    hi (((biprod_isZero_iff _ _).mpr h).of_iso (e i).some)

/-- If the terms of `X` are quotients of objects in a class `P` which contains zero and is closed
under isomorphisms and finite direct sums, then a complex with terms in `P` maps onto `X` in every
degree. If `X` has only finitely many nonzero terms, so does this complex. -/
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
  have hprev : Function.LeftInverse c.next c.prev := fun i ↦ by
    obtain ⟨j, hij⟩ := hc' i
    rw [c.prev_eq' hij, c.next_eq' hij]
  refine ⟨Q, π, fun i ↦ P.prop_of_iso (e i).some.symm
    (P.prop_biprod_of_isClosedUnderBinaryProducts (hG i) (hG _)), hπ, fun hfin ↦ ?_⟩
  have hGfin : {i | ¬ IsZero (G i)}.Finite := hfin.subset fun i ↦ mt (hG₀ i)
  exact finite_setOf_not_isZero_of_iso_biprod e hGfin (hGfin.preimage hprev.injective.injOn)

/-- **Replacement by syzygies.** Let `D n`, for `n : ℕ`, be classes of objects of an abelian
category such that `D 0` contains zero and is closed under isomorphisms and finite direct sums,
every object of `D (n + 1)` is a quotient of an object of `D 0`, and the kernel of every epimorphism
from an object of `D 0` to an object of `D (n + 1)` lies in `D n`. Then every complex with terms in
`D n` receives a quasi-isomorphism from a complex with terms in `D 0`, which has only finitely many
nonzero terms if the given complex does. Every index of the shape must be both the source and the
target of a relation. -/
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
    have hrel (i : ι) : c.Rel i (c.next i) := by
      obtain ⟨j, hij⟩ := hc i
      rwa [c.next_eq' hij]
    have hnext : Function.LeftInverse c.prev c.next := fun i ↦ c.prev_eq' (hrel i)
    -- the terms of the mapping cone are direct sums of terms of `P` and `Q`
    have e (i : ι) := homotopyCofiber.XIsoBiprod (q ≫ kernel.ι π) i (c.next i) (hrel i)
    refine ⟨homotopyCofiber (q ≫ kernel.ι π), homotopyCofiber.mapArrowHom _ _ hc' α ≫
        homotopyCofiber.desc (kernel.ι π) π (Homotopy.ofEq (kernel.condition π)),
      fun i ↦ (D 0).prop_of_iso (e i).symm
        ((D 0).prop_biprod_of_isClosedUnderBinaryProducts (hP _) (hQ i)),
      inferInstance, fun hfin ↦ ?_⟩
    have hN : {i | ¬ IsZero ((kernel π).X i)}.Finite := (hQ₀ hfin).subset fun i hi h ↦
      have := (hS' i).mono_f
      hi (h.of_mono ((kernel.ι π).f i))
    exact finite_setOf_not_isZero_of_iso_biprod (fun i ↦ ⟨e i⟩)
      ((hP₀ hN).preimage hnext.injective.injOn) (hQ₀ hfin)

end HomologicalComplex
