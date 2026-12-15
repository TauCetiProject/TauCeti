/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.LocalCorner

/-!
# The simple-class basis of the graded Grothendieck group of finite-dimensional modules

Let `A` be an algebra over a field `k` with homogeneous pieces `𝒜 : ℤ → Submodule k A`. The
finite-dimensional graded `A`-modules form the full subcategory `TauCeti.gradedBaseFiniteModules`,
with graded Grothendieck group `G₀^gr(fdmod A)` over `ℤ[q,q⁻¹]`. Unlike
`TauCeti.Algebra.Category.GradedModuleCat.CartanMap.SimpleBasis`, which treats finitely generated
modules over a finite-dimensional algebra, `A` itself may be infinite-dimensional here, as for
the polynomial ring `k[y]` or a quiver Hecke algebra: for these, finitely generated graded modules
are the wrong category, since `k[y]` has no class in `G₀^gr(fdmod A)`.

A finite-dimensional graded module has a filtration by graded submodules with simple
subquotients, so the classes of a family of graded simples that is exhaustive up to shift span
`G₀^gr(fdmod A)`. For a degree-zero idempotent `e`, the graded dimension of `e • M` is additive and
shifts with `M`, so it is a `ℤ[q,q⁻¹]`-linear coordinate on `G₀^gr(fdmod A)`. When the
degree-zero part `A₀` is Artinian, for instance finite-dimensional, primitive idempotents of `A₀`
separate graded simples that are pairwise non-isomorphic up to shift
(`TauCeti.GradedModuleCat.exists_isPrimitiveIdempotent_smul_ne_zero_and_pairwise_smul_eq_zero`).
Their coordinates then show that the classes of such a family are linearly independent. So an
exhaustive family of graded simples, pairwise non-isomorphic up to shift, gives a basis of
`G₀^gr(fdmod A)`, and a finite exhaustive family always contains one.

## Main definitions

* `TauCeti.gradedBaseFiniteIdempotentCoordinate`: the coordinate `[M] ↦ gdim(e • M)` on
  `G₀^gr(fdmod A)`.
* `TauCeti.gradedBaseFiniteSimpleClassBasis`: the basis of `G₀^gr(fdmod A)` given by an
  exhaustive family of graded simples pairwise non-isomorphic up to shift, over an Artinian
  degree-zero part.

## Main results

* `TauCeti.span_range_laurentK0_baseFinite_eq_top`: the classes of an exhaustive family of graded
  simples span `G₀^gr(fdmod A)`.
* `TauCeti.linearIndependent_laurentK0_baseFinite_of_smulGradedDimension`: classes with diagonal
  idempotent coordinates are linearly independent.
* `TauCeti.gradedBaseFiniteIdempotentCoordinate_eq_mul_gradedBaseFiniteSimpleClassBasis_repr`:
  the coordinates of the simple-class basis are read off by idempotent coordinates.
* `TauCeti.exists_finset_pairwise_isEmpty_iso_shiftObj`: a finite exhaustive family of graded
  simples contains an exhaustive subfamily that is pairwise non-isomorphic up to shift.
* `TauCeti.exists_basis_laurentK0_baseFinite`: over an Artinian degree-zero part, a finite
  exhaustive family of graded simples yields a finite basis of `G₀^gr(fdmod A)` of simple
  classes.

The spanning induction and idempotent coordinate are modelled on
`TauCeti.span_range_laurentK0_of_eq_top` and `TauCeti.gradedIdempotentCoordinate`. Those
finite-algebra results now specialize the base-finite constructions here.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their degree shifts.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, Graduate Texts in
  Mathematics 13, Springer (1992), Chapter 7, for idempotents with local corner rings.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe uk uA uI

/-! ### Exhaustive subfamilies without repetition -/

section Subfamily

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {I : Type uI}

/-- **A finite exhaustive family of graded simples contains an exhaustive subfamily without
repetitions up to shift.** If every simple graded module in `gradedBaseFiniteModules 𝒜` is a
shift of some `Sᵢ`, then for some finite set `s` of indices it is a shift of some `Sᵢ` with
`i ∈ s`, and the `Sᵢ` with `i ∈ s` are pairwise non-isomorphic up to shift. -/
theorem exists_finset_pairwise_isEmpty_iso_shiftObj [Finite I]
    (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory)
    (hS : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
      ∃ i d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)) :
    ∃ s : Finset I, (∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
        ∃ i ∈ s, ∃ d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ d, IsEmpty ((S i).obj ≅ (S j).obj.shiftObj d) := by
  classical
  have := Fintype.ofFinite I
  -- Take an exhaustive subset of smallest cardinality.
  let E (s : Finset I) : Prop := ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory,
    Simple M.obj → ∃ i ∈ s, ∃ d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image {s | E s} Finset.card
    ⟨Finset.univ, by simpa [E] using fun M hM => (hS M hM)⟩
  rw [Finset.mem_filter] at hs
  refine ⟨s, hs.2, fun i hi j hj hij d => ⟨fun φ => ?_⟩⟩
  -- If `Sᵢ ≅ Sⱼ{d}` with `i ≠ j`, then `Sᵢ` may be dropped from `s`.
  have hE : E (s.erase i) := by
    intro M hM
    obtain ⟨i', hi', d', ⟨ψ⟩⟩ := hs.2 M hM
    by_cases h : i' = i
    · subst h
      exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, d + d',
        ⟨ψ ≪≫ (GradedModuleCat.shiftFunctor d').mapIso φ ≪≫
          (GradedModuleCat.shiftFunctorAddIso 𝒜 d d').app (S j).obj⟩⟩
    · exact ⟨i', Finset.mem_erase.2 ⟨h, hi'⟩, d', ⟨ψ⟩⟩
  have := hmin (s.erase i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩)
  rw [Finset.card_erase_of_mem hi] at this
  have := Finset.card_pos.2 ⟨i, hi⟩
  omega

end Subfamily

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {I : Type uI}

/-! ### Spanning -/

section Span

variable (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory)

/-- A finite-dimensional graded module which is neither zero nor simple has a nonzero proper graded
submodule `Y` with quotient `C`, so `[M] = [Y] + [C]` with both `Y` and `C` of smaller
dimension. -/
private theorem exists_laurentK0_baseFinite_eq_add
    (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) (hM : ¬IsZero M.obj)
    (hs : ¬Simple M.obj) :
    ∃ Y C : (gradedBaseFiniteModules 𝒜).FullSubcategory,
      Module.finrank k Y.obj < Module.finrank k M.obj ∧
        Module.finrank k C.obj < Module.finrank k M.obj ∧
          LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M =
            LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) Y +
              LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) C := by
  obtain ⟨Y, f, hf, hYfinite, hCfinite, _, hYdim, hCdim⟩ :=
    M.obj.exists_mono_cokernel_finrank_lt hM hs
  let T : ShortComplex (gradedBaseFiniteModules 𝒜).FullSubcategory :=
    ShortComplex.mk (X₁ := ⟨Y, gradedBaseFiniteModules_iff.2 hYfinite⟩)
      (X₃ := ⟨GradedModuleCat.cokernelObj f, gradedBaseFiniteModules_iff.2 hCfinite⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk (GradedModuleCat.cokernelπ f))
      ((gradedBaseFiniteModules 𝒜).ι.map_injective (by simp))
  have hT : (gradedBaseFiniteModulesExactStructure 𝒜).Conflation T :=
    (gradedBaseFiniteModulesExactStructure_conflation_iff T).2
      (GradedModuleCat.shortExact_cokernelπ f)
  exact ⟨T.X₁, T.X₃, hYdim, hCdim, LaurentK0.of_conflation.{uA} _ hT⟩

/-- **The classes of an exhaustive family of graded simples span `G₀^gr(fdmod A)`** over
`ℤ[q,q⁻¹]`: if every finite-dimensional simple graded module is isomorphic to a shift `Sᵢ{d}` of
a member of the family, the classes `[Sᵢ]` span the graded Grothendieck group of
finite-dimensional graded modules. -/
theorem span_range_laurentK0_baseFinite_eq_top
    (hS : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
      ∃ i d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)) :
    Submodule.span (LaurentPolynomial ℤ)
        (Set.range fun i => LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i)) =
      ⊤ := by
  set G := Submodule.span (LaurentPolynomial ℤ)
    (Set.range fun i => LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i))
  -- The class of every finite-dimensional graded module lies in `G`, by strong induction on its
  -- dimension.
  have hmem (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) :
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M ∈ G := by
    induction hn : Module.finrank k M.obj using Nat.strong_induction_on generalizing M with
    | _ n ih =>
    -- A zero module has zero class.
    by_cases hM : IsZero M.obj
    · have hM' : IsZero M := IsZero.of_full_of_faithful_of_isZero (gradedBaseFiniteModules 𝒜).ι M hM
      rw [← LaurentK0.ofExactK0_exactK0_of.{uA}, ExactK0.of_eq_zero_of_isZero.{uA} hM', map_zero]
      exact G.zero_mem
    -- A simple module is a shift `Sᵢ{d}`, with class `qᵈ [Sᵢ]`.
    by_cases hs : Simple M.obj
    · obtain ⟨i, d, ⟨e⟩⟩ := hS M hs
      rw [LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _ e :
          M ≅ ⟨(S i).obj.shiftObj d, gradedBaseFiniteModules_shiftObj (S i).property d⟩),
        laurentK0_baseFinite_of_shiftObj]
      exact G.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    -- Otherwise the class splits into two classes of smaller dimension.
    obtain ⟨Y, C, hY, hC, h⟩ := exists_laurentK0_baseFinite_eq_add M hM hs
    rw [h]
    exact G.add_mem (ih _ (hn ▸ hY) Y rfl) (ih _ (hn ▸ hC) C rfl)
  refine top_unique fun x _ => ?_
  clear ‹x ∈ ⊤›
  obtain ⟨x, rfl⟩ :=
    (LaurentK0.ofExactK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)).surjective x
  induction x using ExactK0.induction_on with
  | zero => simp
  | of M => simpa using hmem M
  | add x y hx hy => simpa using Submodule.add_mem _ hx hy
  | neg x hx => simpa using Submodule.neg_mem _ hx

end Span

/-! ### Idempotent coordinates -/

section Coordinate

variable {e : A}

/-- The graded dimension of `e • M` as a shift-compatible invariant of finite-dimensional graded
modules. -/
private def baseFiniteSmulGradedDimensionInvariant (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    GradedExactStructure.ShiftInvariant (gradedBaseFiniteModulesExactStructure 𝒜)
      (laurentTAut ℤ (LaurentPolynomial ℤ)) where
  obj M := M.obj.smulGradedDimension e
  map_conflation S hS := by
    rw [gradedBaseFiniteModulesExactStructure_conflation_iff] at hS
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₁ :=
      inferInstanceAs (Module.Finite k S.X₁.obj)
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₂ :=
      inferInstanceAs (Module.Finite k S.X₂.obj)
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₃ :=
      inferInstanceAs (Module.Finite k S.X₃.obj)
    exact GradedModuleCat.smulGradedDimension_shortExact he he₀ hS
  map_shift M := by
    -- The restricted shift agrees with the ambient shift `M ↦ M{1}` up to isomorphism.
    have : Module.Finite k
        (((gradedBaseFiniteModules 𝒜).ι ⋙ (GradedModuleCat.shift 𝒜).functor).obj M) :=
      inferInstanceAs (Module.Finite k M.obj)
    have : Module.Finite k
        (((gradedBaseFiniteModulesExactStructure 𝒜).shift.functor ⋙
          (gradedBaseFiniteModules 𝒜).ι).obj M) :=
      inferInstanceAs
        (Module.Finite k ((gradedBaseFiniteModulesExactStructure 𝒜).shift.functor.obj M).obj)
    refine (GradedModuleCat.smulGradedDimension_congr e
      ((gradedBaseFiniteModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)).app M)).trans ?_
    rw [laurentTAut_apply, smul_eq_mul]
    exact M.obj.smulGradedDimension_shiftObj e 1

/-- **The idempotent coordinate on `G₀^gr(fdmod A)`**: the `ℤ[q,q⁻¹]`-linear map sending the
class of a finite-dimensional graded module `M` to the graded dimension `∑ₚ dim_k(e • Mₚ) qᵖ` of
`e • M`, for an idempotent `e` of degree zero. -/
def gradedBaseFiniteIdempotentCoordinate (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentPolynomial ℤ :=
  LaurentK0.lift _ (baseFiniteSmulGradedDimensionInvariant he he₀)

/-- The idempotent coordinate of the class `[M]` is the graded dimension of `e • M`. -/
@[simp]
theorem gradedBaseFiniteIdempotentCoordinate_of (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0)
    (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) :
    gradedBaseFiniteIdempotentCoordinate he he₀
        (LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M) =
      M.obj.smulGradedDimension e :=
  LaurentK0.lift_of.{uA} _ M

/-- **Classes with diagonal idempotent coordinates are linearly independent** in
`G₀^gr(fdmod A)`: if the graded dimension of `eᵢ • Sⱼ` is nonzero for `i = j` and `0` otherwise,
for degree-zero idempotents `eᵢ`, the classes `[Sⱼ]` are linearly independent over
`ℤ[q,q⁻¹]`. -/
theorem linearIndependent_laurentK0_baseFinite_of_smulGradedDimension {e : I → A}
    (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
    (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory)
    (hne : Pairwise fun i j => (S j).obj.smulGradedDimension (e i) = 0)
    (hself : ∀ i, (S i).obj.smulGradedDimension (e i) ≠ 0) :
    LinearIndependent (LaurentPolynomial ℤ) fun i =>
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i) := by
  refine linearIndependent_iff'.2 fun s g hrel i hi => ?_
  have h := congr(gradedBaseFiniteIdempotentCoordinate (he i) (he₀ i) $hrel)
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by simp [hne hji.symm])
    (fun hi' => absurd hi hi')] at h
  simpa [hself i] using h

end Coordinate

/-! ### The simple-class basis -/

section Basis

variable [GradedAlgebra 𝒜] [IsArtinianRing (𝒜 0)]
  (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory) (hsimple : ∀ i, Simple (S i).obj)
  (hpair : Pairwise fun i j => ∀ d, IsEmpty ((S i).obj ≅ (S j).obj.shiftObj d))

include hsimple hpair in
/-- **The classes of graded simples pairwise non-isomorphic up to shift are linearly
independent** in `G₀^gr(fdmod A)`, when the degree-zero part `A₀` is Artinian. -/
theorem linearIndependent_laurentK0_baseFinite_of_pairwise :
    LinearIndependent (LaurentPolynomial ℤ) fun i =>
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i) := by
  have := hsimple
  obtain ⟨e, he, hne, hzero⟩ :=
    GradedModuleCat.exists_isPrimitiveIdempotent_smul_ne_zero_and_pairwise_smul_eq_zero
      (fun i => (S i).obj) hpair
  refine linearIndependent_laurentK0_baseFinite_of_smulGradedDimension
    (fun i => SetLike.GradeZero.isIdempotentElem_coe.2 (he i).isIdempotentElem)
    (fun i => (e i).property) S (fun i j hij => ?_) fun i => ?_
  · exact (GradedModuleCat.smulGradedDimension_eq_zero_iff _ _).2 (hzero hij)
  · obtain ⟨x, hx⟩ := hne i
    exact fun h => hx ((GradedModuleCat.smulGradedDimension_eq_zero_iff _ _).1 h x)

variable (hS : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
  ∃ i d, Nonempty (M.obj ≅ (S i).obj.shiftObj d))

/-- **The simple-class basis of `G₀^gr(fdmod A)`** over `ℤ[q,q⁻¹]`, for an algebra whose
degree-zero part is Artinian: its basis vector at `i` is the class `[Sᵢ]`, for a family of
finite-dimensional graded simples which are pairwise non-isomorphic up to shift and such that
every finite-dimensional graded simple is a shift of one of them. -/
def gradedBaseFiniteSimpleClassBasis :
    Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)) :=
  Module.Basis.mk (linearIndependent_laurentK0_baseFinite_of_pairwise S hsimple hpair)
    (span_range_laurentK0_baseFinite_eq_top S hS).ge

/-- The basis vector of `TauCeti.gradedBaseFiniteSimpleClassBasis` at `i` is the class `[Sᵢ]`. -/
@[simp]
theorem gradedBaseFiniteSimpleClassBasis_apply (i : I) :
    gradedBaseFiniteSimpleClassBasis S hsimple hpair hS i =
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i) :=
  Module.Basis.mk_apply _ _ i

/-- **Coordinates in the simple-class basis.** For a degree-zero idempotent `e` with
`gdim(e • Sⱼ) = 0` for `j ≠ i`, the idempotent coordinate of `e` is the `i`th coordinate in
`TauCeti.gradedBaseFiniteSimpleClassBasis`, scaled by `gdim(e • Sᵢ)`. -/
theorem gradedBaseFiniteIdempotentCoordinate_eq_mul_gradedBaseFiniteSimpleClassBasis_repr
    {e : A} (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) (i : I)
    (hne : ∀ j, j ≠ i → (S j).obj.smulGradedDimension e = 0)
    (x : LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)) :
    gradedBaseFiniteIdempotentCoordinate he he₀ x =
      (S i).obj.smulGradedDimension e *
        (gradedBaseFiniteSimpleClassBasis S hsimple hpair hS).repr x i := by
  classical
  refine LinearMap.congr_fun ((gradedBaseFiniteSimpleClassBasis S hsimple hpair hS).ext
    (f₁ := gradedBaseFiniteIdempotentCoordinate he he₀) (f₂ := (S i).obj.smulGradedDimension e •
      (gradedBaseFiniteSimpleClassBasis S hsimple hpair hS).coord i) fun j => ?_) x
  rw [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    gradedBaseFiniteSimpleClassBasis_apply, gradedBaseFiniteIdempotentCoordinate_of,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with hji
  · subst hji
    exact (mul_one _).symm
  · exact (hne j hji).trans (mul_zero _).symm

end Basis

/-- **`G₀^gr(fdmod A)` is free on the classes of the graded simples.** Let `A` be a graded algebra
over a field whose degree-zero part is Artinian, for instance finite-dimensional. If finitely many
finite-dimensional graded simples exhaust all of them up to shift, then there are finitely many
graded simples `L₀, …, L_(r-1)`, again exhaustive up to shift, whose classes form a basis of the
graded Grothendieck group of finite-dimensional graded modules over `ℤ[q,q⁻¹]`. -/
theorem exists_basis_laurentK0_baseFinite [GradedAlgebra 𝒜] [IsArtinianRing (𝒜 0)] [Finite I]
    (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory) (hsimple : ∀ i, Simple (S i).obj)
    (hS : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
      ∃ i d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)) :
    ∃ (r : ℕ) (L : Fin r → (gradedBaseFiniteModules 𝒜).FullSubcategory)
      (b : Module.Basis (Fin r) (LaurentPolynomial ℤ)
        (LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜))),
      (∀ i, Simple (L i).obj) ∧
        (∀ i, b i = LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (L i)) ∧
        ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
          ∃ i d, Nonempty (M.obj ≅ (L i).obj.shiftObj d) := by
  obtain ⟨s, hs, hpair⟩ := exists_finset_pairwise_isEmpty_iso_shiftObj S hS
  let σ := s.equivFin
  let L (i : Fin s.card) := S (σ.symm i)
  have hpairL : Pairwise fun i j => ∀ d, IsEmpty ((L i).obj ≅ (L j).obj.shiftObj d) :=
    fun i j hij => hpair _ (σ.symm i).property _ (σ.symm j).property
      fun h => hij (σ.symm.injective (Subtype.ext h))
  have hL : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
      ∃ i d, Nonempty (M.obj ≅ (L i).obj.shiftObj d) := by
    intro M hM
    obtain ⟨i, hi, d, ⟨φ⟩⟩ := hs M hM
    exact ⟨σ ⟨i, hi⟩, d, by simpa only [L, Equiv.symm_apply_apply] using ⟨φ⟩⟩
  exact ⟨s.card, L, gradedBaseFiniteSimpleClassBasis L (fun i => hsimple _) hpairL hL,
    fun i => hsimple _, gradedBaseFiniteSimpleClassBasis_apply L _ hpairL hL, hL⟩

end TauCeti
