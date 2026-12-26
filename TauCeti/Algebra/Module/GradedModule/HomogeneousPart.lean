/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMulAction
public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous parts of linear maps

The degree-`r` part of a map sends a homogeneous input of degree `p` to the
degree-`(p + r)` projection of its image. Summing over the finite homogeneous decomposition
of the input defines this operation even when the map is not a finite sum of homogeneous maps.
The degrees lie in any cancellative commutative additive monoid, for example `ℤ` or the character
lattice of a torus.

`InternalGrading.homogeneousPart` is linear over the coefficient semiring of the grading.
`InternalGrading.homogeneousPartOfGradedSMul` instead preserves linearity over a graded scalar
semiring acting compatibly on both modules. Its action need not be related to the coefficient
action by a scalar tower.

The construction is shared by homogeneous splittings, polynomial-linear retractions, and the
degree-zero lift that makes projective underlying modules projective in the graded category.
Likewise, a map of degree `r` with values in the range of an injective degree-zero map factors
through it by a map of degree `r`: injectivity forces the ungraded factorization to be
homogeneous.

Homogeneous parts are not multiplicative in general. They are when the degrees are partially
ordered, with addition reflecting the order, and for every `p` the map `f` sends the piece of degree
`p` into the sum of the pieces of degree at least `p + r`, and `g` sends it into the sum of the
pieces of degree at least `p + s`: then the degree-`(s + r)` part of `f ∘ g` is the composite of the
degree-`r` part of `f` and the degree-`s` part of `g`
(`InternalGrading.homogeneousPart_comp_of_not_le`).

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  projective modules and the homogeneous-component argument.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

universe uι uk uA uM uN uP

variable {ι : Type uι} [AddCancelCommMonoid ι] [DecidableEq ι] {k : Type uk} [Semiring k]
  {M : Type uM} [AddCommMonoid M] [Module k M]
  {N : Type uN} [AddCommMonoid N] [Module k N]
  (G : InternalGrading k M ι) (H : InternalGrading k N ι)

-- Assemble additively so the scalar action on a map need not agree with the coefficient action.
private def homogeneousPartAddHom (f : M →+ N) (r : ι) : M →+ N :=
  (DirectSum.toAddMonoid fun p ↦
    (AddSubmonoidClass.subtype (H.piece (p + r))).comp <|
      (DFinsupp.evalAddMonoidHom (p + r)).comp <|
        (DirectSum.decomposeAddEquiv H.piece).toAddMonoidHom.comp <|
          f.comp (AddSubmonoidClass.subtype (G.piece p))).comp
    (DirectSum.decomposeAddEquiv G.piece).toAddMonoidHom

private theorem homogeneousPartAddHom_apply_of_mem (f : M →+ N) (r : ι)
    {p : ι} {x : M} (hx : x ∈ G.piece p) :
    homogeneousPartAddHom G H f r x = (DirectSum.decompose H.piece (f x) (p + r) : N) := by
  simp [homogeneousPartAddHom, DirectSum.decompose_of_mem G.piece hx, DFinsupp.evalAddMonoidHom]

private theorem homogeneousPartAddHom_map_smul {A : Type uA}
    [DistribSMul A M] [DistribSMul A N] (f : M →+ N) (r s : ι) (a : A)
    (hf : ∀ x, f (a • x) = a • f x)
    (hG : ∀ ⦃p : ι⦄ ⦃x : M⦄, x ∈ G.piece p → a • x ∈ G.piece (p + s))
    (hH : ∀ ⦃p : ι⦄ ⦃y : N⦄, y ∈ H.piece p → a • y ∈ H.piece (p + s)) (x : M) :
    homogeneousPartAddHom G H f r (a • x) = a • homogeneousPartAddHom G H f r x := by
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous p x =>
    rw [homogeneousPartAddHom_apply_of_mem G H f r (hG x.property), hf,
      homogeneousPartAddHom_apply_of_mem G H f r x.property]
    rw [add_right_comm p s r]
    exact (DirectSum.map_decompose_shift H.piece H.piece (DistribSMul.toAddMonoidHom N a)
      (· + s) (add_left_injective s) (fun _ _ hy ↦ hH hy) (p + r) (f x)).symm
  | add x y hx hy => simp [smul_add, hx, hy]

/-- The degree-`r` part of a coefficient-linear map. On each degree-`p` input component it
retains the degree-`(p + r)` component of the image. -/
def homogeneousPart (f : M →ₗ[k] N) (r : ι) : M →ₗ[k] N where
  toFun := homogeneousPartAddHom G H f.toAddMonoidHom r
  map_add' := map_add _
  map_smul' a x := homogeneousPartAddHom_map_smul G H f.toAddMonoidHom r 0 a
    (f.map_smul a) (fun _ _ hx ↦ by simpa using (G.piece _).smul_mem a hx)
    (fun _ _ hy ↦ by simpa using (H.piece _).smul_mem a hy) x

/-- The value of a homogeneous part on a homogeneous input. -/
theorem homogeneousPart_apply_of_mem (f : M →ₗ[k] N) (r : ι)
    {p : ι} {x : M} (hx : x ∈ G.piece p) :
    G.homogeneousPart H f r x = (DirectSum.decompose H.piece (f x) (p + r) : N) :=
  homogeneousPartAddHom_apply_of_mem G H f.toAddMonoidHom r hx

/-- A homogeneous part commutes with any scalar whose action shifts both gradings by the same
degree and commutes with the original map. -/
theorem homogeneousPart_apply_smul {A : Type uA} [DistribSMul A M] [DistribSMul A N]
    (f : M →ₗ[k] N) (r s : ι) (a : A) (hf : ∀ x, f (a • x) = a • f x)
    (hG : ∀ ⦃p : ι⦄ ⦃x : M⦄, x ∈ G.piece p → a • x ∈ G.piece (p + s))
    (hH : ∀ ⦃p : ι⦄ ⦃y : N⦄, y ∈ H.piece p → a • y ∈ H.piece (p + s)) (x : M) :
    G.homogeneousPart H f r (a • x) = a • G.homogeneousPart H f r x :=
  homogeneousPartAddHom_map_smul G H f.toAddMonoidHom r s a hf hG hH x

/-- The degree-`r` part is homogeneous of degree `r`. -/
@[simp]
theorem isHomogeneous_homogeneousPart (f : M →ₗ[k] N) (r : ι) :
    LinearMap.IsHomogeneous (G.homogeneousPart H f r) G.piece H.piece r := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [G.homogeneousPart_apply_of_mem H f r hx]
  exact (DirectSum.decompose H.piece (f x) (p + r)).property

/-- Taking the component at the degree of a homogeneous map recovers the map. -/
@[simp]
theorem homogeneousPart_eq_self (f : M →ₗ[k] N) (r : ι)
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    G.homogeneousPart H f r = f := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  rw [G.homogeneousPart_apply_of_mem H f r hx]
  exact DirectSum.decompose_of_mem_same H.piece (hf.map_mem hx)

/-- A map is fixed by its degree-`r` component exactly when it is homogeneous of degree `r`. -/
@[simp]
theorem homogeneousPart_eq_self_iff (f : M →ₗ[k] N) (r : ι) :
    G.homogeneousPart H f r = f ↔ LinearMap.IsHomogeneous f G.piece H.piece r := by
  constructor
  · intro hf
    rw [← hf]
    exact G.isHomogeneous_homogeneousPart H f r
  · exact G.homogeneousPart_eq_self H f r

/-- Taking a homogeneous part preserves addition of maps. -/
@[simp]
theorem homogeneousPart_add (f g : M →ₗ[k] N) (r : ι) :
    G.homogeneousPart H (f + g) r = G.homogeneousPart H f r + G.homogeneousPart H g r := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  simp [G.homogeneousPart_apply_of_mem H (f + g) r hx,
    G.homogeneousPart_apply_of_mem H f r hx, G.homogeneousPart_apply_of_mem H g r hx]

section Composition

variable {P : Type uP} [AddCommMonoid P] [Module k P] (I : InternalGrading k P ι)

-- Work with the shared additive construction: a graded-scalar map need not be coefficient-linear.
private theorem comp_homogeneousPartAddHom_apply_of_mem {A : Type uA} [Semiring A]
    [Module A N] [Module A P] (f : M →+ N) (r : ι) {g : N →ₗ[A] P} {s : ι}
    (hg : LinearMap.IsHomogeneous g H.piece I.piece s)
    {p : ι} {x : M} (hx : x ∈ G.piece p) :
    g (homogeneousPartAddHom G H f r x) =
      homogeneousPartAddHom G I (g.toAddMonoidHom.comp f) (r + s) x := by
  rw [homogeneousPartAddHom_apply_of_mem G H f r hx,
    homogeneousPartAddHom_apply_of_mem G I (g.toAddMonoidHom.comp f) (r + s) hx,
    hg.map_decompose, add_assoc]
  rfl

private theorem homogeneousPartAddHom_comp_apply_of_mem {A : Type uA} [Semiring A]
    [Module A M] [Module A N] (f : N →+ P) (r : ι) {g : M →ₗ[A] N} {s : ι}
    (hg : LinearMap.IsHomogeneous g G.piece H.piece s)
    {p : ι} {x : M} (hx : x ∈ G.piece p) :
    homogeneousPartAddHom G I (f.comp g.toAddMonoidHom) (s + r) x =
      homogeneousPartAddHom H I f r (g x) := by
  rw [homogeneousPartAddHom_apply_of_mem G I (f.comp g.toAddMonoidHom) (s + r) hx,
    homogeneousPartAddHom_apply_of_mem H I f r (hg.map_mem hx), add_assoc]
  rfl

/-- Postcomposition by a degree-`s` homogeneous coefficient-linear map shifts the selected
component by `s`. -/
theorem comp_homogeneousPart (f : M →ₗ[k] N) (r : ι) {g : N →ₗ[k] P} {s : ι}
    (hg : LinearMap.IsHomogeneous g H.piece I.piece s) :
    g.comp (G.homogeneousPart H f r) = G.homogeneousPart I (g.comp f) (r + s) := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  exact comp_homogeneousPartAddHom_apply_of_mem G H I f.toAddMonoidHom r hg hx

/-- Precomposition by a degree-`s` homogeneous coefficient-linear map shifts the selected
component by `s`. -/
theorem homogeneousPart_comp (f : N →ₗ[k] P) (r : ι) {g : M →ₗ[k] N} {s : ι}
    (hg : LinearMap.IsHomogeneous g G.piece H.piece s) :
    G.homogeneousPart I (f.comp g) (s + r) = (H.homogeneousPart I f r).comp g := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  exact homogeneousPartAddHom_comp_apply_of_mem G H I f.toAddMonoidHom r hg hx

/-- Lowest homogeneous parts are multiplicative. Let the degrees be partially ordered, with addition
reflecting the order. Suppose that for every `p` the map `f` sends the piece of degree `p` into the
sum of the pieces of degree at least `p + r`, and `g` sends it into the sum of the pieces of degree
at least `p + s`. Then the degree-`(s + r)` part of the composite is the composite of the two parts.
-/
theorem homogeneousPart_comp_of_not_le [PartialOrder ι] [AddRightReflectLE ι] {f : N →ₗ[k] P}
    {g : M →ₗ[k] N} {r s : ι}
    (hf : ∀ ⦃p q : ι⦄, ¬ p + r ≤ q → ∀ y ∈ H.piece p,
      (DirectSum.decompose I.piece (f y) q : P) = 0)
    (hg : ∀ ⦃p q : ι⦄, ¬ p + s ≤ q → ∀ x ∈ G.piece p,
      (DirectSum.decompose H.piece (g x) q : N) = 0) :
    G.homogeneousPart I (f.comp g) (s + r) =
      (H.homogeneousPart I f r).comp (G.homogeneousPart H g s) := by
  classical
  refine G.linearMap_ext fun p x hx ↦ ?_
  have hsum : (DirectSum.decompose I.piece (f (g x)) (p + (s + r)) : P) =
      ∑ q ∈ (DirectSum.decompose H.piece (g x)).support,
        (DirectSum.decompose I.piece (f (DirectSum.decompose H.piece (g x) q))
          (p + s + r) : P) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose H.piece (g x)]
    rw [map_sum, DirectSum.coe_decompose_sum, add_assoc]
  rw [G.homogeneousPart_apply_of_mem I _ _ hx, LinearMap.comp_apply, hsum, LinearMap.comp_apply,
    G.homogeneousPart_apply_of_mem H g s hx,
    H.homogeneousPart_apply_of_mem I f r (DirectSum.decompose H.piece (g x) (p + s)).property]
  refine Finset.sum_eq_single (p + s) (fun q _ hq ↦ ?_) fun hp ↦ ?_
  · by_cases h : p + s ≤ q
    · exact hf (fun h' ↦ hq (le_antisymm (le_of_add_le_add_right h') h)) _
        (DirectSum.decompose H.piece (g x) q).property
    · rw [hg h x hx, map_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero]
  · rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero, map_zero,
      DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

end Composition

section GradedSMul

variable {A : Type uA} [Semiring A] [Module A M] [Module A N]
  {S : Type*} [SetLike S A] [AddSubmonoidClass S A] (𝒜 : ι → S)
  [DirectSum.Decomposition 𝒜] [SetLike.GradedSMul 𝒜 G.piece] [SetLike.GradedSMul 𝒜 H.piece]

include 𝒜 in
private theorem homogeneousPartAddHom_map_smul_of_graded (f : M →ₗ[A] N) (r : ι)
    (a : A) (x : M) :
    homogeneousPartAddHom G H f.toAddMonoidHom r (a • x) =
      a • homogeneousPartAddHom G H f.toAddMonoidHom r x := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    exact homogeneousPartAddHom_map_smul G H f.toAddMonoidHom r i (a : A)
      (f.map_smul a)
          (fun _ _ hx ↦ by simpa [add_comm] using SetLike.GradedSMul.smul_mem a.property hx)
      (fun _ _ hy ↦ by simpa [add_comm] using SetLike.GradedSMul.smul_mem a.property hy) x
  | add a b ha hb => simp [add_smul, ha, hb]

/-- The degree-`r` part of an `A`-linear map for a common graded scalar action. The coefficient
and scalar semirings may act independently, and the scalar pieces may be any additive subobjects.
-/
def homogeneousPartOfGradedSMul (f : M →ₗ[A] N) (r : ι) : M →ₗ[A] N where
  toFun := homogeneousPartAddHom G H f.toAddMonoidHom r
  map_add' := map_add _
  map_smul' := homogeneousPartAddHom_map_smul_of_graded G H 𝒜 f r

/-- On a homogeneous input, the graded-scalar homogeneous part selects the output component. -/
theorem homogeneousPartOfGradedSMul_apply_of_mem (f : M →ₗ[A] N) (r : ι)
    {p : ι} {x : M} (hx : x ∈ G.piece p) :
    G.homogeneousPartOfGradedSMul H 𝒜 f r x =
      (DirectSum.decompose H.piece (f x) (p + r) : N) :=
  homogeneousPartAddHom_apply_of_mem G H f.toAddMonoidHom r hx

/-- The graded-scalar homogeneous part has the selected degree. -/
@[simp]
theorem isHomogeneous_homogeneousPartOfGradedSMul (f : M →ₗ[A] N) (r : ι) :
    LinearMap.IsHomogeneous (G.homogeneousPartOfGradedSMul H 𝒜 f r)
      G.piece H.piece r := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 f r hx]
  exact (DirectSum.decompose H.piece (f x) (p + r)).property

/-- Taking the component at the degree of a homogeneous graded-scalar map recovers the map. -/
@[simp]
theorem homogeneousPartOfGradedSMul_eq_self (f : M →ₗ[A] N) (r : ι)
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    G.homogeneousPartOfGradedSMul H 𝒜 f r = f := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  rw [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 f r hx]
  exact DirectSum.decompose_of_mem_same H.piece (hf.map_mem hx)

/-- A homogeneous graded-scalar map has no component away from its degree. -/
theorem homogeneousPartOfGradedSMul_eq_zero_of_ne (f : M →ₗ[A] N) {r s : ι}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece s) (hrs : r ≠ s) :
    G.homogeneousPartOfGradedSMul H 𝒜 f r = 0 := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  rw [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 f r hx, LinearMap.zero_apply]
  exact DirectSum.decompose_of_mem_ne H.piece (hf.map_mem hx) fun h ↦
    hrs (add_left_cancel h.symm)

/-- A graded-scalar map out of a finitely generated module has only finitely many nonzero
homogeneous parts. -/
theorem exists_finset_homogeneousPartOfGradedSMul_eq_zero [Module.Finite A M] (f : M →ₗ[A] N) :
    ∃ d : Finset ι, ∀ r ∉ d, G.homogeneousPartOfGradedSMul H 𝒜 f r = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  -- The degree-`r` part vanishes on each component `xₚ` of a generator `x` unless `p + r` is in
  -- the support of `f xₚ`.
  refine ⟨s.biUnion fun x ↦ (DirectSum.decompose G.piece x).support.biUnion fun p ↦
      (DirectSum.decompose H.piece (f (DirectSum.decompose G.piece x p))).support.preimage (p + ·)
        (add_right_injective p).injOn,
    fun r hr ↦ LinearMap.ext_on hs fun x hx ↦ ?_⟩
  rw [LinearMap.zero_apply, ← DirectSum.sum_support_decompose G.piece x, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 f r
    (DirectSum.decompose G.piece x p).property]
  by_contra hne
  exact hr (Finset.mem_biUnion.2 ⟨x, Finset.mem_coe.1 hx, Finset.mem_biUnion.2 ⟨p, hp,
    Finset.mem_preimage.2 (DFinsupp.mem_support_iff.2 fun h ↦ hne (by simp [h]))⟩⟩)

/-- A graded-scalar map is fixed by its degree-`r` component exactly when it has degree `r`. -/
@[simp]
theorem homogeneousPartOfGradedSMul_eq_self_iff (f : M →ₗ[A] N) (r : ι) :
    G.homogeneousPartOfGradedSMul H 𝒜 f r = f ↔
      LinearMap.IsHomogeneous f G.piece H.piece r := by
  constructor
  · intro hf
    rw [← hf]
    exact G.isHomogeneous_homogeneousPartOfGradedSMul H 𝒜 f r
  · exact G.homogeneousPartOfGradedSMul_eq_self H 𝒜 f r

/-- Taking a graded-scalar homogeneous part preserves addition. -/
@[simp]
theorem homogeneousPartOfGradedSMul_add (f g : M →ₗ[A] N) (r : ι) :
    G.homogeneousPartOfGradedSMul H 𝒜 (f + g) r =
      G.homogeneousPartOfGradedSMul H 𝒜 f r + G.homogeneousPartOfGradedSMul H 𝒜 g r := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  simp [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 (f + g) r hx,
    G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 f r hx,
    G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 g r hx]

variable {P : Type uP} [AddCommMonoid P] [Module k P] [Module A P]
  (I : InternalGrading k P ι) [SetLike.GradedSMul 𝒜 I.piece]

/-- Postcomposition by a degree-`s` homogeneous map shifts the selected component by `s`. -/
theorem comp_homogeneousPartOfGradedSMul (f : M →ₗ[A] N) (r : ι) {g : N →ₗ[A] P} {s : ι}
    (hg : LinearMap.IsHomogeneous g H.piece I.piece s) :
    g.comp (G.homogeneousPartOfGradedSMul H 𝒜 f r) =
      G.homogeneousPartOfGradedSMul I 𝒜 (g.comp f) (r + s) := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  exact comp_homogeneousPartAddHom_apply_of_mem G H I f.toAddMonoidHom r hg hx

/-- Precomposition by a degree-`s` homogeneous map shifts the selected component by `s`. -/
theorem homogeneousPartOfGradedSMul_comp (f : N →ₗ[A] P) (r : ι) {g : M →ₗ[A] N} {s : ι}
    (hg : LinearMap.IsHomogeneous g G.piece H.piece s) :
    G.homogeneousPartOfGradedSMul I 𝒜 (f.comp g) (s + r) =
      (H.homogeneousPartOfGradedSMul I 𝒜 f r).comp g := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  exact homogeneousPartAddHom_comp_apply_of_mem G H I f.toAddMonoidHom r hg hx

end GradedSMul

section Factorization

variable {A : Type uA} [Semiring A] [Module A M] [Module A N]
  {P : Type uP} [AddCommMonoid P] [Module k P] [Module A P] (I : InternalGrading k P ι)

/-- **Homogeneous factorization through an injective map.** If `f` is injective and homogeneous
of degree zero, then a map of degree `r` whose range lies in the range of `f` factors through `f`
by a map of degree `r`. -/
theorem exists_isHomogeneous_comp_eq_of_injective {f : M →ₗ[A] N} (hf : Function.Injective f)
    (hf₀ : LinearMap.IsHomogeneous f G.piece H.piece 0) {χ : P →ₗ[A] N} {r : ι}
    (hχ : LinearMap.IsHomogeneous χ I.piece H.piece r)
    (hrange : _root_.LinearMap.range χ ≤ _root_.LinearMap.range f) :
    ∃ a : P →ₗ[A] M, LinearMap.IsHomogeneous a I.piece G.piece r ∧ f.comp a = χ := by
  -- Injectivity gives an ungraded factorization `a`.
  let a : P →ₗ[A] M := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (χ.codRestrict (_root_.LinearMap.range f) fun x ↦ hrange (_root_.LinearMap.mem_range_self χ x))
  have ha : f.comp a = χ := _root_.LinearMap.ext fun x ↦ by simp [a]
  refine ⟨a, ?_, ha⟩
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  -- Applying the injective degree-zero map `f` shows that `a x` equals its degree-`(p + r)`
  -- component, since `f (a x) = χ x` already has degree `p + r`.
  have hax : a x = homogeneousPartAddHom I G a.toAddMonoidHom r x := hf <| by
    rw [comp_homogeneousPartAddHom_apply_of_mem I G H a.toAddMonoidHom r hf₀ hx, add_zero,
      homogeneousPartAddHom_apply_of_mem I H _ r hx]
    rw [AddMonoidHom.comp_apply, _root_.LinearMap.toAddMonoidHom_coe,
      _root_.LinearMap.toAddMonoidHom_coe, ← _root_.LinearMap.comp_apply, ha]
    exact (DirectSum.decompose_of_mem_same H.piece (hχ.map_mem hx)).symm
  rw [hax, homogeneousPartAddHom_apply_of_mem I G _ r hx]
  exact (DirectSum.decompose G.piece (a x) (p + r)).property

end Factorization

end TauCeti.InternalGrading
