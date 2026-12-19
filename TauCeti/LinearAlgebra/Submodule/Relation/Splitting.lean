/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Compatible lifts of the regular quotient of a linear relation

The regular quotient of a linear relation `C` admits a section intertwining its
automorphism with `C` whenever the quotient is finite projective. Over a field
only the quotient needs to be finite-dimensional.

We lift pairs first. Their failure to match at consecutive arguments takes values
in C♭. Each of the two summands of C♭ gives a correction by finite recursion,
one for the relation and one for its inverse. The resulting section need not
be natural.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, Lemma 4.6.
-/

public section

namespace Submodule

open LinearMap

section Lifting

variable {R P M N : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A finitely generated family of vectors reachable from zero admits a common
bound on the number of steps. -/
theorem exists_le_iterate_relImage_bot (C : Submodule R (M × M)) {U : Submodule R M}
    (hU : U.FG) (h : U ≤ C.relFiniteChain) : ∃ n : ℕ, U ≤ C.relImage^[n] ⊥ := by
  rw [relFiniteChain_eq_iSup] at h
  have hd := (C.relImage_mono.monotone_iterate_of_le_map bot_le).directed_le
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isCompactElement_iff_le_of_directed_sSup_le U).mp
    ((fg_iff_compact U).mp hU) _ (Set.range_nonempty _) hd.directedOn_range h
  exact ⟨n, hn⟩

variable [Module.Projective R P]

/-- A linear family of outputs in a relational image, indexed by a projective
module, has a linear family of witnesses in the input submodule. -/
theorem exists_linearMap_of_mem_relImage (C : Submodule R (M × N)) {U : Submodule R M}
    (f : P →ₗ[R] N) (hf : ∀ x, f x ∈ C.relImage U) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ U ∧ (g x, f x) ∈ C := by
  let D := C ⊓ U.comap (LinearMap.fst R M N)
  let p := (LinearMap.snd R M N).domRestrict D
  have hp : ∀ x, f x ∈ p.range := by
    intro x
    obtain ⟨y, hy, h⟩ := mem_relImage.mp (hf x)
    exact ⟨⟨(y, f x), h, hy⟩, rfl⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p.rangeRestrict
    (f.codRestrict _ hp) (range_eq_top.mp (range_rangeRestrict p))
  refine ⟨(LinearMap.fst R M N).domRestrict D ∘ₗ l, fun x ↦ ?_⟩
  have e : (l x).val.2 = f x := congrArg Subtype.val (LinearMap.congr_fun hl x)
  rw [← e]
  exact ⟨(l x).property.2, (l x).property.1⟩

variable (C : Submodule R (M × M))

-- Lift a predecessor p of f. Solving the shorter problem for p ∘ T
-- gives q, and adding the pair (p, f) gives the correction q + p.
private theorem correct_iterate (T : P →ₗ[R] P) (n : ℕ) (f : P →ₗ[R] M)
    (hf : ∀ x, f x ∈ C.relImage^[n] ⊥) (hi : ∀ x, f x ∈ C.relInv.relInfiniteChain) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ C.relFlat ∧ (g x, g (T x) + f x) ∈ C := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, fun x ↦ ⟨C.relFlat.zero_mem, ?_⟩⟩
    have hx : f x = 0 := by simpa using hf x
    simp only [LinearMap.zero_apply, zero_add, hx]
    exact C.zero_mem
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at hf
    obtain ⟨p, hp⟩ := C.exists_linearMap_of_mem_relImage f hf
    have hpi (x) : p x ∈ C.relInv.relInfiniteChain :=
      C.relInv.relImage_relInfiniteChain.le
        (mem_relImage.mpr ⟨f x, hi x, mem_relInv.mpr (hp x).2⟩)
    obtain ⟨q, hq⟩ := ih (p ∘ₗ T) (fun x ↦ (hp (T x)).1) (fun x ↦ hpi (T x))
    refine ⟨q + p, fun x ↦ ⟨C.relFlat.add_mem (hq x).1 ?_, ?_⟩⟩
    · rw [relFlat_def]
      exact mem_sup_right (mem_inf.mpr ⟨C.mem_relFiniteChain.mpr ⟨n, (hp x).1⟩, hpi x⟩)
    · exact C.add_mem (hq x).2 (hp x).2

private theorem correct_finiteChain [Module.Finite R P] (T : P →ₗ[R] P) (f : P →ₗ[R] M)
    (hf : ∀ x, f x ∈ C.relFiniteChain ⊓ C.relInv.relInfiniteChain) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ C.relFlat ∧ (g x, g (T x) + f x) ∈ C := by
  obtain ⟨n, hn⟩ := C.exists_le_iterate_relImage_bot (fg_range f)
    (by rintro _ ⟨x, rfl⟩; exact (hf x).1)
  exact C.correct_iterate T n f (fun x ↦ hn (mem_range_self f x)) (fun x ↦ (hf x).2)

end Lifting

variable {R P M : Type*} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module R M] (C : Submodule R (M × M))

section Correction

variable [Module.Projective R P] [Module.Finite R P]

-- Moving an output error to the input of the inverse relation requires
-- shifting the argument back once for each end of the pair.
private theorem correct_inv (T : P ≃ₗ[R] P) (f : P →ₗ[R] M)
    (hf : ∀ x, f x ∈ C.relInfiniteChain ⊓ C.relInv.relFiniteChain) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ C.relFlat ∧ (g x, g (T x) + f x) ∈ C := by
  let a := f ∘ₗ T.symm.toLinearMap
  obtain ⟨u, hu⟩ := C.relInv.correct_finiteChain T.symm.toLinearMap
    (a ∘ₗ T.symm.toLinearMap) (by
      rw [relInv_relInv, inf_comm]
      exact fun x ↦ hf (T.symm (T.symm x)))
  refine ⟨-(u + a), fun x ↦ ⟨C.relFlat.neg_mem (C.relFlat.add_mem ?_ ?_), ?_⟩⟩
  · exact C.relFlat_relInv.le (hu x).1
  · rw [relFlat_def]
    exact mem_sup_left (hf (T.symm x))
  · simpa only [a, neg_add_rev, LinearMap.add_apply, LinearMap.neg_apply, coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.symm_apply_apply,
      neg_add_cancel_comm, Prod.swap_prod_mk, Prod.neg_mk] using
      C.neg_mem (mem_relInv.mp (hu (T x)).2)

/-- Solve the inhomogeneous relation along an automorphism of a finite projective
module. Any error in C♭ can be absorbed by a correction still taking values in C♭. -/
theorem exists_relFlat_correction (T : P ≃ₗ[R] P) (f : P →ₗ[R] M)
    (hf : ∀ x, f x ∈ C.relFlat) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ C.relFlat ∧ (g x, g (T x) + f x) ∈ C := by
  let A := C.relInfiniteChain ⊓ C.relInv.relFiniteChain
  let B := C.relFiniteChain ⊓ C.relInv.relInfiniteChain
  -- A witness a for the output f x splits it into a and f x - a.
  let D := B.comap (LinearMap.snd R M M - LinearMap.fst R M M)
  have hd (x) : f x ∈ D.relImage A := by
    obtain ⟨a, ha, b, hb, e⟩ := C.mem_relFlat.mp (hf x)
    refine mem_relImage.mpr ⟨a, ha, ?_⟩
    simpa [D, B, ← e] using hb
  obtain ⟨a, ha⟩ := D.exists_linearMap_of_mem_relImage f hd
  obtain ⟨u, hu⟩ := C.correct_inv T a (fun x ↦ (ha x).1)
  obtain ⟨v, hv⟩ := C.correct_finiteChain T.toLinearMap (f - a) (fun x ↦ (ha x).2)
  refine ⟨u + v, fun x ↦ ⟨C.relFlat.add_mem (hu x).1 (hv x).1, ?_⟩⟩
  simpa only [LinearMap.add_apply, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply,
    Prod.mk_add_mk, add_add_add_comm (u (T x)) (a x) (v (T x)), add_sub_cancel] using
    C.add_mem (hu x).2 (hv x).2

end Correction

/-- An intertwiner from an automorphism of a finite projective module to the
regular quotient lifts to a linear map taking each step into the relation.
This also applies to a finite projective source when the quotient is large. -/
theorem exists_relRegular_lift [Module.Projective R P] [Module.Finite R P]
    (T : P ≃ₗ[R] P) (f : P →ₗ[R] C.RelRegular)
    (hf : ∀ x, C.relRegularEquiv (f x) = f (T x)) :
    ∃ s : P →ₗ[R] C.relSharp, ∀ x,
      (C.relFlat.submoduleOf C.relSharp).mkQ (s x) = f x ∧
        ((s x).val, (s (T x)).val) ∈ C := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property C.relRegularFst f
    C.relRegularFst_surjective
  let a := (LinearMap.fst R _ _).domRestrict C.relSharpRestrict ∘ₗ l
  let b := (LinearMap.snd R _ _).domRestrict C.relSharpRestrict ∘ₗ l
  have ha (x) : (C.relFlat.submoduleOf C.relSharp).mkQ (a x) = f x :=
    (C.relRegularFst_apply (l x)).symm.trans (LinearMap.congr_fun hl x)
  -- The pairs (a x, b x) are related, but b x need only agree with a (T x) modulo C♭.
  let d := b - a ∘ₗ T.toLinearMap
  have hd (x) : (d x).val ∈ C.relFlat := by
    have e : C.relRegularSnd (l x) = f (T x) := by
      rw [← relRegularEquiv_apply_relRegularFst, ← hf, ← LinearMap.comp_apply, hl]
    rw [relRegularSnd_apply] at e
    exact mem_submoduleOf.mp ((Quotient.eq _).mp (e.trans (ha (T x)).symm))
  obtain ⟨g, hg⟩ := C.exists_relFlat_correction T (C.relSharp.subtype ∘ₗ d) hd
  let u := g.codRestrict C.relSharp (fun x ↦ C.relFlat_le_relSharp (hg x).1)
  refine ⟨a - u, fun x ↦ ⟨?_, ?_⟩⟩
  · have hu : (C.relFlat.submoduleOf C.relSharp).mkQ (u x) = 0 :=
      (Quotient.mk_eq_zero _).mpr (mem_submoduleOf.mpr (hg x).1)
    rw [LinearMap.sub_apply, map_sub, ha, hu, sub_zero]
  · have hab : ((a x).val, (b x).val) ∈ C := C.mem_relSharpRestrict.mp (l x).property
    simpa only [u, d, LinearMap.sub_apply, AddSubgroupClass.coe_sub, codRestrict_apply,
      coe_comp, coe_subtype, Function.comp_apply, LinearEquiv.coe_toLinearMap, Prod.mk_sub_mk,
      sub_add_eq_sub_sub, sub_sub_sub_cancel_left] using C.sub_mem hab (hg x).2

/-- A finite projective regular quotient has a linear section compatible with its
automorphism. The representatives at consecutive arguments are related by `C`. -/
theorem exists_relRegular_section [Module.Projective R C.RelRegular]
    [Module.Finite R C.RelRegular] :
    ∃ s : C.RelRegular →ₗ[R] C.relSharp, ∀ x,
      (C.relFlat.submoduleOf C.relSharp).mkQ (s x) = x ∧
        ((s x).val, (s (C.relRegularEquiv x)).val) ∈ C :=
  C.exists_relRegular_lift C.relRegularEquiv LinearMap.id (fun _ ↦ rfl)

/-- Any section of the quotient map gives a complement of C♭ in C♯,
viewed in the original module. -/
theorem relFlat_disjoint_range_and_sup_eq_relSharp (s : C.RelRegular →ₗ[R] C.relSharp)
    (hs : ∀ x, (C.relFlat.submoduleOf C.relSharp).mkQ (s x) = x) :
    Disjoint C.relFlat (C.relSharp.subtype ∘ₗ s).range ∧
      C.relFlat ⊔ (C.relSharp.subtype ∘ₗ s).range = C.relSharp := by
  constructor
  · rw [disjoint_def]
    rintro _ h ⟨x, rfl⟩
    have hx : x = 0 := (hs x).symm.trans ((Quotient.mk_eq_zero _).mpr h)
    simp [hx]
  · refine le_antisymm (sup_le C.relFlat_le_relSharp ?_) ?_
    · rintro _ ⟨x, rfl⟩
      exact (s x).property
    intro x hx
    let y : C.relSharp := ⟨x, hx⟩
    let z := (C.relFlat.submoduleOf C.relSharp).mkQ y
    have h : y - s z ∈ C.relFlat.submoduleOf C.relSharp :=
      (Quotient.eq _).mp (hs z).symm
    exact mem_sup.mpr ⟨x - (s z).val, mem_submoduleOf.mp h, (s z).val,
      ⟨z, rfl⟩, sub_add_cancel _ _⟩

/-- On the representatives of a compatible section, the relation detects exactly
the pairs given by the regular automorphism. -/
theorem mem_iff_relRegularEquiv_eq (s : C.RelRegular →ₗ[R] C.relSharp)
    (hs : ∀ x, (C.relFlat.submoduleOf C.relSharp).mkQ (s x) = x)
    (hc : ∀ x, ((s x).val, (s (C.relRegularEquiv x)).val) ∈ C) (x y : C.RelRegular) :
    ((s x).val, (s y).val) ∈ C ↔ C.relRegularEquiv x = y := by
  constructor
  · intro h
    exact (congrArg C.relRegularEquiv (hs x).symm).trans
      ((C.relRegularEquiv_apply_mk h).trans (hs y))
  · rintro rfl
    exact hc x

/-- Splitting lemma for linear relations. If the regular quotient is finite
projective, C♯ is the internal direct sum of C♭ and a submodule `U`. The
restriction to `U` is the graph of the regular automorphism transported by
an equivalence identifying each class with a representative in `U`. -/
theorem exists_relRegular_complement [Module.Projective R C.RelRegular]
    [Module.Finite R C.RelRegular] :
    ∃ (U : Submodule R M) (e : C.RelRegular ≃ₗ[R] U),
      Disjoint C.relFlat U ∧ C.relFlat ⊔ U = C.relSharp ∧
      (∀ x, ∃ y : C.relSharp, y.val = (e x).val ∧
        (C.relFlat.submoduleOf C.relSharp).mkQ y = x) ∧
      C.comap (U.subtype.prodMap U.subtype) =
        ((e.symm.trans C.relRegularEquiv).trans e).toLinearMap.graph := by
  obtain ⟨s, hs⟩ := C.exists_relRegular_section
  let f := C.relSharp.subtype ∘ₗ s
  have hi : Function.Injective f :=
    C.relSharp.subtype_injective.comp
      (Function.LeftInverse.injective (g := (C.relFlat.submoduleOf C.relSharp).mkQ)
        (fun x ↦ (hs x).1))
  let e := LinearEquiv.ofInjective f hi
  obtain ⟨hd, he⟩ := C.relFlat_disjoint_range_and_sup_eq_relSharp s (fun x ↦ (hs x).1)
  refine ⟨f.range, e, hd, he, fun x ↦ ⟨s x, rfl, (hs x).1⟩, ?_⟩
  ext ⟨u, v⟩
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  rw [mem_comap, LinearMap.mem_graph_iff]
  simp only [prodMap_apply, subtype_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, e.injective.eq_iff]
  exact (C.mem_iff_relRegularEquiv_eq s (fun z ↦ (hs z).1) (fun z ↦ (hs z).2) x y).trans
    eq_comm

end Submodule
