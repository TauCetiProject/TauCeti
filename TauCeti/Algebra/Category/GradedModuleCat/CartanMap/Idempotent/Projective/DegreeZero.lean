/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.Basic
public import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Artinian

/-!
# Graded indecomposable projectives from primitive idempotents of degree zero

Let `A` be a `k`-algebra graded by `𝒜 : ℤ → Submodule k A`, and let `A₀` be its degree-zero
subalgebra. A graded endomorphism of the graded projective `A f`, for an idempotent `f` of degree
zero, is right multiplication by its value at `f`, an element of the degree-zero corner `f A₀ f`.
So if `f` is primitive in `A₀`, the graded module `A f` has no idempotent graded endomorphisms
other than `0` and the identity and is indecomposable among the finite graded projectives. The
idempotent `f` need not be primitive in `A`.

If `A₀` is Artinian, `1` is a sum of orthogonal primitive idempotents of `A₀`. These idempotents
exhaust the finite graded indecomposable projectives up to shift when the finite graded
projectives form a Krull–Schmidt category. Both conditions hold when the homogeneous pieces of
`A` are finite over an Artinian coefficient ring. Over a field, if the homogeneous pieces are
finite-dimensional and vanish below some degree, finitely many of these `A f`, pairwise
non-isomorphic up to shift, have classes forming a basis of `K₀^gr(proj A)` over `ℤ[q,q⁻¹]`.

For a quotient of graded algebras along which degree-zero idempotents lift, such as the
quotient map from a quiver Hecke algebra to a cyclotomic quotient, it follows that every finite
graded indecomposable projective over the quotient is a shift of the projective of the image of
a degree-zero idempotent upstairs.

## Main results

* `TauCeti.exists_isPrimitiveIdempotent_isExhaustiveGradedIndecomposableProjectiveFamily`:
  a finite complete orthogonal family of primitive degree-zero idempotents exhausts the
  indecomposable graded projectives up to shift.

* `TauCeti.indecomposable_gradedIdempotentProjective`: `A f` is indecomposable for `f`
  primitive in `A₀`.
* `TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`:
  every finite graded indecomposable projective over an algebra with Artinian degree zero and
  Krull–Schmidt finite graded projectives is a shift of `A f` for an idempotent `f` primitive in
  `A₀`.
* `TauCeti.exists_basis_laurentK0_gradedIdempotentProjective`: over a field, if the homogeneous
  pieces of `A` are finite-dimensional and vanish below some degree, finitely many such `A f`,
  exhaustive and pairwise non-isomorphic up to shift, have classes forming a basis of
  `K₀^gr(proj A)`.
* `TauCeti.isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map`:
  if degree-zero idempotents lift along a map `π : B → A`, the graded projectives `A π(b)`
  exhaust the finite graded indecomposable projectives up to shift.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded projective modules.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), §6, for the graded
  indecomposable projectives of cyclotomic quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe uk uA

section Indecomposable

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- **The graded projective `A f` of an idempotent primitive in the degree-zero part is
indecomposable** among the finite graded projectives. The idempotent `f` need not be primitive in
`A`: a graded endomorphism of `A f` is right multiplication by an element of `f A₀ f`. Compare
`TauCeti.indecomposable_ofIdeal_span_singleton`, which assumes primitivity in `A`. -/
theorem indecomposable_gradedIdempotentProjective {f : 𝒜 0} (hf : IsPrimitiveIdempotent f) :
    Indecomposable (gradedIdempotentProjective
      (SetLike.GradeZero.isIdempotentElem_coe.2 hf.isIdempotentElem) f.property) := by
  have hfi : IsIdempotentElem (f : A) :=
    SetLike.GradeZero.isIdempotentElem_coe.2 hf.isIdempotentElem
  have hI : (Ideal.span {(f : A)} : Ideal A).IsHomogeneous 𝒜 :=
    Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, f.property⟩
  have hf' : (f : A) ≠ 0 := fun h => hf.ne_zero (Subtype.ext h)
  refine indecomposable_of_idempotent_eq_zero_or_id (fun h => hf' ?_) fun φ hφ => ?_
  · -- A zero object has a trivial underlying module, so its generator `f` vanishes.
    have : Subsingleton (Ideal.span {(f : A)} : Ideal A) := ModuleCat.isZero_iff_subsingleton.1
      (((gradedFiniteProjectiveModules 𝒜).ι ⋙ GradedModuleCat.toModuleCat).map_isZero h)
    simpa using congrArg Subtype.val (Subsingleton.elim (spanSingletonGenerator (f : A)) 0)
  -- The value `g` of `φ` at the generator lies in the degree-zero corner `f A₀ f`.
  obtain ⟨g, hg⟩ : ∃ g : A, (φ.hom.hom (spanSingletonGenerator (f : A)) : A) = g := ⟨_, rfl⟩
  have hmul (x : (Ideal.span {(f : A)} : Ideal A)) : (φ.hom.hom x : A) = (x : A) * g :=
    hg ▸ coe_apply_eq_mul_apply_generator hfi φ.hom.hom x
  have hg₀ : g ∈ 𝒜 0 := hg ▸ (GradedModuleCat.mem_ofIdeal_piece_iff hI).1
    (GradedModuleCat.map_mem φ.hom ((GradedModuleCat.mem_ofIdeal_piece_iff hI).2 (by simp)))
  have hgf : g * f = g := hg ▸
    (mem_span_singleton_iff_mul_eq_self hfi).1 (φ.hom.hom (spanSingletonGenerator _)).property
  have hfg : f * g = g := by
    rw [← coe_spanSingletonGenerator (f : A), ← hmul, hg]
  have hgg : g * g = g := by
    have := congrArg Subtype.val
      (LinearMap.congr_fun (GradedModuleCat.isIdempotentElem_hom_hom hφ).eq
        (spanSingletonGenerator (f : A)))
    rwa [mul_apply_eq_comp, hmul, hg] at this
  -- Primitivity in `A₀` makes `g` equal to `0` or `f`, and `φ` is right multiplication by `g`.
  rcases hf.eq_zero_or_eq (f := (⟨g, hg₀⟩ : 𝒜 0)) (SetLike.GradeZero.isIdempotentElem_coe.1 hgg)
    (Subtype.ext hfg) (Subtype.ext hgf) with h | h
  · have h0 : φ.hom.hom = 0 := LinearMap.ext fun x => Subtype.ext <| by
      simp [hmul, show g = 0 from congrArg Subtype.val h]
    exact .inl (ObjectProperty.hom_ext _ (GradedModuleCat.hom_ext h0))
  · have h1 : φ.hom.hom = LinearMap.id := LinearMap.ext fun x => Subtype.ext <| by
      simp [hmul, show g = f from congrArg Subtype.val h,
        (mem_span_singleton_iff_mul_eq_self hfi).1 x.property]
    exact .inr (ObjectProperty.hom_ext _ (GradedModuleCat.hom_ext h1))

end Indecomposable

section Classification

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [IsArtinianRing (𝒜 0)]
  [IsKrullSchmidt (gradedFiniteProjectiveModules 𝒜).FullSubcategory]

/-- A complete family of orthogonal primitive idempotents of `A₀` whose graded projectives
`A eᵢ` exhaust the finite graded indecomposable projectives up to shift, when `A₀` is Artinian
and the finite graded projectives form a Krull–Schmidt category. -/
theorem exists_isPrimitiveIdempotent_isExhaustiveGradedIndecomposableProjectiveFamily :
    ∃ (n : ℕ) (e : Fin n → 𝒜 0) (hprim : ∀ i, IsPrimitiveIdempotent (e i)),
      CompleteOrthogonalIdempotents e ∧
      IsExhaustiveGradedIndecomposableProjectiveFamily fun i ↦ gradedIdempotentProjective
        (SetLike.GradeZero.isIdempotentElem_coe.2 (hprim i).isIdempotentElem) (e i).property := by
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (𝒜 0)
  have hI (i : Fin n) : (Ideal.span {(e i : A)} : Ideal A).IsHomogeneous 𝒜 :=
    Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, (e i).property⟩
  exact ⟨n, e, hprim, he,
    isExhaustiveGradedIndecomposableProjectiveFamily_of_completeOrthogonalIdempotents
      (he.map (SetLike.GradeZero.subring 𝒜).subtype) hI
      (fun i => indecomposable_gradedIdempotentProjective (hprim i))⟩

/-- **Every finite graded indecomposable projective is a shift of `A f`** for an idempotent `f`
of degree zero that is primitive in the Artinian degree-zero part `A₀`, when the finite graded
projectives form a Krull–Schmidt category. -/
theorem exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective
    (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) (hM : Indecomposable M) :
    ∃ (f : 𝒜 0) (hf : IsPrimitiveIdempotent f) (d : ℤ),
      Nonempty (M ≅ ⟨(gradedIdempotentProjective
          (SetLike.GradeZero.isIdempotentElem_coe.2 hf.isIdempotentElem) f.property).obj.shiftObj d,
        gradedFiniteProjectiveModules_shiftObj (gradedIdempotentProjective _ _).property d⟩) := by
  obtain ⟨n, e, hprim, -, hP⟩ :=
    exists_isPrimitiveIdempotent_isExhaustiveGradedIndecomposableProjectiveFamily (𝒜 := 𝒜)
  obtain ⟨i, d, ⟨φ⟩⟩ := (isExhaustiveGradedIndecomposableProjectiveFamily_iff _).1 hP M hM
  exact ⟨e i, hprim i, d, ⟨φ⟩⟩

/-- **Degree-zero idempotents lifted along a map give exhaustive graded projectives.** Let
`π : B → A` be multiplicative and `B₀ ⊆ B` a subset sent into `A₀`, such that every idempotent of
`A₀` is the image of an idempotent of `B₀`. Then the graded projectives `A π(b)`, for the
idempotents `b ∈ B₀`, exhaust the finite graded indecomposable projectives up to shift, when
`A₀` is Artinian and the finite graded projectives form a Krull–Schmidt category. This
applies to a quotient map of graded algebras along which degree-zero idempotents lift. -/
theorem isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map
    {B F : Type*} [Mul B] [FunLike F B A] [MulHomClass F B A] (π : F) {B₀ : Set B}
    (hπ : ∀ b ∈ B₀, π b ∈ 𝒜 0)
    (hlift : ∀ x ∈ 𝒜 0, IsIdempotentElem x → ∃ b ∈ B₀, IsIdempotentElem b ∧ π b = x) :
    IsExhaustiveGradedIndecomposableProjectiveFamily
      (fun b : {b : B // b ∈ B₀ ∧ IsIdempotentElem b} =>
        gradedIdempotentProjective (b.property.2.map π) (hπ b b.property.1)) := by
  refine (isExhaustiveGradedIndecomposableProjectiveFamily_iff _).2 fun M hM => ?_
  obtain ⟨⟨f, hf₀⟩, hf, d, ⟨φ⟩⟩ :=
    exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective M hM
  obtain ⟨b, hb, hbi, rfl⟩ :=
    hlift f hf₀ (SetLike.GradeZero.isIdempotentElem_coe.2 hf.isIdempotentElem)
  exact ⟨⟨b, hb, hbi⟩, d, ⟨φ⟩⟩

end Classification

section Basis

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [∀ p, Module.Finite k (𝒜 p)]

/-- **The graded projectives `A f` of primitive degree-zero idempotents give a basis of
`K₀^gr(proj A)`**: there are finitely
many idempotents `fⱼ` of degree zero, primitive in `A₀`, whose classes `[A fⱼ]` form a
`ℤ[q,q⁻¹]`-basis of the Laurent Grothendieck group of finite graded projectives. The `A fⱼ` meet
every finite graded indecomposable projective up to shift and are pairwise non-isomorphic up to
shift. This holds over a
graded algebra vanishing below some degree, with finite-dimensional homogeneous pieces. The lower
bound is needed: over the Laurent polynomial ring
`k[t, t⁻¹]`, with `t` of degree `1`, `A ≅ A{1}`, so `(1 - q)[A] = 0`. -/
theorem exists_basis_laurentK0_gradedIdempotentProjective {b : ℤ} (h𝒜 : ∀ p < b, 𝒜 p = ⊥) :
    ∃ (J : Type) (_ : Finite J) (f : J → 𝒜 0) (hf : ∀ j, IsPrimitiveIdempotent (f j))
      (B : Module.Basis J (LaurentPolynomial ℤ)
        (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜))),
      (∀ j, B j = LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
          (hf j).isIdempotentElem) (f j).property)) ∧
      IsExhaustiveGradedIndecomposableProjectiveFamily (fun j ↦ gradedIdempotentProjective
        (SetLike.GradeZero.isIdempotentElem_coe.2 (hf j).isIdempotentElem) (f j).property) ∧
      Pairwise fun i j ↦ ∀ d, IsEmpty
        (gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
          (hf i).isIdempotentElem) (f i).property ≅
          ⟨(gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
            (hf j).isIdempotentElem) (f j).property).obj.shiftObj d,
            gradedFiniteProjectiveModules_shiftObj
              (gradedIdempotentProjective _ _).property d⟩) := by
  have := SetLike.GradeZero.isArtinianRing 𝒜
  obtain ⟨n, e, hprim, -, hP⟩ :=
    exists_isPrimitiveIdempotent_isExhaustiveGradedIndecomposableProjectiveFamily (𝒜 := 𝒜)
  obtain ⟨s, B, hB, hs, hnoniso⟩ := exists_basis_laurentK0_projective h𝒜 _
    (fun i ↦ indecomposable_gradedIdempotentProjective (hprim i)) hP
  exact ⟨s, inferInstance, fun j ↦ e j, fun j ↦ hprim j, B, hB, hs, hnoniso⟩

end Basis

end TauCeti
