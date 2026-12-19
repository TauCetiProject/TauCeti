/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Projective
public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Basic
import TauCeti.LinearAlgebra.LinearMap.Comp
import Mathlib.Tactic.Abel

/-!
# Compatible lifts of the regular quotient of a linear relation

The regular quotient of a linear relation `C` admits a section intertwining its
automorphism with `C` whenever the quotient is finite projective. Over a field
only the quotient needs to be finite-dimensional.

We lift representatives and then choose related successors linearly.
Their failure to match at consecutive arguments takes values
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

variable {R P M : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid M] [Module R M] [Module.Projective R P]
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
  · convert C.neg_mem (mem_relInv.mp (hu (T x)).2) using 1
    ext <;> simp [a]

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
  convert C.add_mem (hu x).2 (hv x).2 using 1
  ext
  · simp
  · simp only [LinearMap.add_apply, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply,
      Prod.mk_add_mk]
    abel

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
  let Q := C.relFlat.submoduleOf C.relSharp
  obtain ⟨a, ha'⟩ := Module.projective_lifting_property Q.mkQ f Q.mkQ_surjective
  have ha (x) : Q.mkQ (a x) = f x := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun ha' x
  have hs (x) : (C.relSharp.subtype ∘ₗ a) x ∈ C.relInv.relImage C.relSharp := by
    rw [LinearMap.comp_apply, Submodule.subtype_apply]
    obtain ⟨y, hy, h⟩ := C.exists_relSharp_succ (a x).property
    exact mem_relImage.mpr ⟨y, hy, mem_relInv.mpr h⟩
  obtain ⟨b₀, hb⟩ := C.relInv.exists_linearMap_of_mem_relImage _ hs
  let b := b₀.codRestrict C.relSharp (fun x ↦ (hb x).1)
  have hab (x) : ((a x).val, (b x).val) ∈ C := by
    simpa only [b, Prod.swap_prod_mk, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      Submodule.subtype_apply]
      using mem_relInv.mp (hb x).2
  -- The pairs (a x, b x) are related, but b x need only agree with a (T x) modulo C♭.
  let d := b - a ∘ₗ T.toLinearMap
  have hd (x) : (C.relSharp.subtype ∘ₗ d) x ∈ C.relFlat := by
    have e : Q.mkQ (b x) = f (T x) :=
      (C.relRegularEquiv_apply_mk (hab x)).symm.trans
        ((congrArg C.relRegularEquiv (ha x)).trans (hf x))
    simp only [d, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      LinearEquiv.coe_toLinearMap]
    exact mem_submoduleOf.mp ((Quotient.eq _).mp (e.trans (ha (T x)).symm))
  obtain ⟨g, hg⟩ := C.exists_relFlat_correction T (C.relSharp.subtype ∘ₗ d) hd
  let u := g.codRestrict C.relSharp (fun x ↦ C.relFlat_le_relSharp (hg x).1)
  refine ⟨a - u, fun x ↦ ⟨?_, ?_⟩⟩
  · have hu : (C.relFlat.submoduleOf C.relSharp).mkQ (u x) = 0 :=
      (Quotient.mk_eq_zero _).mpr (mem_submoduleOf.mpr (hg x).1)
    rw [LinearMap.sub_apply, map_sub, ha, hu, sub_zero]
  · convert C.sub_mem (hab x) (hg x).2 using 1
    ext
    · simp [u]
    · simp only [u, d, LinearMap.sub_apply, AddSubgroupClass.coe_sub, codRestrict_apply,
        coe_comp, coe_subtype, Function.comp_apply, LinearEquiv.coe_toLinearMap, Prod.mk_sub_mk]
      abel

/-- A finite projective regular quotient has a linear section compatible with its
automorphism. The representatives at consecutive arguments are related by `C`. -/
theorem exists_relRegular_section [Module.Projective R C.RelRegular]
    [Module.Finite R C.RelRegular] :
    ∃ s : C.RelRegular →ₗ[R] C.relSharp, ∀ x,
      (C.relFlat.submoduleOf C.relSharp).mkQ (s x) = x ∧
        ((s x).val, (s (C.relRegularEquiv x)).val) ∈ C :=
  C.exists_relRegular_lift C.relRegularEquiv LinearMap.id (fun _ ↦ rfl)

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
  have hl : Function.LeftInverse (C.relFlat.submoduleOf C.relSharp).mkQ s :=
    fun x ↦ (hs x).1
  let e := LinearEquiv.ofInjective f (C.relSharp.subtype_injective.comp hl.injective)
  have hc := (LinearMap.isCompl_range_ker_of_leftInverse
    (f := s) (g := (C.relFlat.submoduleOf C.relSharp).mkQ) hl).symm
  rw [ker_mkQ] at hc
  have hm : (C.relFlat.submoduleOf C.relSharp).map C.relSharp.subtype = C.relFlat := by
    rw [submoduleOf, map_comap_subtype, inf_eq_right.mpr C.relFlat_le_relSharp]
  refine ⟨f.range, e, ?_, ?_, fun x ↦ ⟨s x, by simp [e, f], (hs x).1⟩, ?_⟩
  · simpa only [f, LinearMap.range_comp, hm] using
      Submodule.disjoint_map C.relSharp.subtype_injective hc.disjoint
  · simpa only [f, LinearMap.range_comp, Submodule.map_sup, hm, map_subtype_top] using
      congrArg (Submodule.map C.relSharp.subtype) hc.sup_eq_top
  ext ⟨u, v⟩
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  rw [mem_comap, LinearMap.mem_graph_iff]
  simp only [prodMap_apply, subtype_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, e.injective.eq_iff]
  simp only [e, LinearEquiv.ofInjective_apply, f, LinearMap.comp_apply, subtype_apply]
  exact (C.mem_iff_relRegularEquiv_eq s (fun z ↦ (hs z).1) (fun z ↦ (hs z).2) x y).trans
    eq_comm

end Submodule
