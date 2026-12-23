/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Int.Order.Units
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.Tactic.Abel

/-!
# Contractions of modules with a differential

`LinearContraction` packages contraction data without side conditions on the homotopy.
`LinearSpecialContraction.toLinearContraction` forgets the side conditions of a special
contraction. Normalization of weak contractions is developed in
`TauCeti.Algebra.Homology.Contraction.Linear.Normalization`.

A *special contraction* of a module `M` with an endomorphism `dM` onto a module `N` with an
endomorphism `dN` consists of linear maps `incl : N → M` and `proj : M → N` commuting with the
endomorphisms, a homotopy `h : M → M` with

`proj ∘ incl = 1`,   `dM h + h dM = 1 - incl ∘ proj`,

and the three side conditions `h ∘ incl = 0`, `proj ∘ h = 0`, `h ∘ h = 0`.  When `dM` and `dN`
square to zero this is the classical strong deformation retract of differential modules.  The
square of `dN` is in any case the compression of the square of `dM` to the retract
(`LinearContraction.dN_comp_dN`), so once `dM` squares to zero a separate requirement
that `dN` square to zero would be redundant; nothing in the data forces `dM` itself to square to
zero.

`TauCeti.SpecialContraction` packages the same notion degreewise, for cochain complexes in a
preadditive category.  The present total-module form is the one homological perturbation theory
operates on: the perturbation series inverts an endomorphism of the *total* module, and the bar
constructions it is applied to are modules with an internal grading, not degreewise objects.  The
orientation of the contracting equation, with `1 - incl ∘ proj` on the right, is the one fixed by
`TauCeti.Contraction`; the identity contraction `LinearSpecialContraction.refl` therefore has zero
homotopy.

## Main definitions

* `TauCeti.LinearContraction`: a contraction of `(M, dM)` onto `(N, dN)` without side conditions.
* `TauCeti.LinearSpecialContraction`: a special contraction of `(M, dM)` onto `(N, dN)`.
* `TauCeti.LinearSpecialContraction.refl`: the identity contraction.
* `TauCeti.LinearSpecialContraction.unitsSMul`: a special contraction rescaled by a sign `u = ±1`,
  a contraction of `(M, u • dM)` onto `(N, u • dN)`.
* `TauCeti.LinearSpecialContraction.ofHomotopy`: the special contraction onto a retract with
  coordinates `i₀`, `p₀`, built from a homotopy `h` with `h ∘ h = 0` and `h ∘ dM ∘ h = h`.

## Main results

* `TauCeti.LinearContraction.dN_comp_dN`: the square of `dN` is `proj ∘ dM ∘ dM ∘ incl`;
  in particular `dN` squares to zero when `dM` does.
* `TauCeti.LinearContraction.isHomogeneous_dN`: `dN` has the degree of `dM` when the
  inclusion and projection have degree zero.
* `TauCeti.LinearContraction.comp_dN_eq_dN_comp`: `dN` commutes with a family of endomorphisms
  of `N` when `dM` commutes with a family of endomorphisms of `M` intertwined with it by the
  inclusion and the projection.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
* M. Crainic, *On the perturbation lemma, and deformations*, Section 2.
-/

public section

universe uR uM uN uP

namespace TauCeti

variable {R : Type uR} {M : Type uM} {N : Type uN} [Semiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A contraction of modules with endomorphisms, without side conditions on its homotopy.
For square-zero endomorphisms this is a deformation retract of differential modules. -/
@[ext]
structure LinearContraction (dM : Module.End R M) (dN : Module.End R N) where
  /-- The inclusion of the retract. -/
  incl : N →ₗ[R] M
  /-- The projection onto the retract. -/
  proj : M →ₗ[R] N
  /-- The contracting homotopy. -/
  homotopy : Module.End R M
  /-- The inclusion is a chain map. -/
  dM_comp_incl : dM ∘ₗ incl = incl ∘ₗ dN
  /-- The projection is a chain map. -/
  proj_comp_dM : proj ∘ₗ dM = dN ∘ₗ proj
  /-- The projection retracts the inclusion. -/
  proj_comp_incl : proj ∘ₗ incl = LinearMap.id
  /-- The homotopy contracts the complementary idempotent. -/
  dM_comp_homotopy_add_homotopy_comp_dM :
    dM ∘ₗ homotopy + homotopy ∘ₗ dM = LinearMap.id - incl ∘ₗ proj

namespace LinearContraction

attribute [simp] dM_comp_incl proj_comp_dM proj_comp_incl

variable {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN)
  {P : Type uP} [AddCommMonoid P] [Module R P]

@[simp]
theorem proj_comp_incl_assoc (f : P →ₗ[R] N) : c.proj ∘ₗ c.incl ∘ₗ f = f := by
  rw [← LinearMap.comp_assoc, c.proj_comp_incl, LinearMap.id_comp]

@[simp]
theorem dM_comp_incl_assoc (f : P →ₗ[R] N) : dM ∘ₗ c.incl ∘ₗ f = c.incl ∘ₗ dN ∘ₗ f := by
  rw [← LinearMap.comp_assoc, c.dM_comp_incl, LinearMap.comp_assoc]

@[simp]
theorem proj_comp_dM_assoc (f : P →ₗ[R] M) : c.proj ∘ₗ dM ∘ₗ f = dN ∘ₗ c.proj ∘ₗ f := by
  rw [← LinearMap.comp_assoc, c.proj_comp_dM, LinearMap.comp_assoc]

@[simp]
theorem proj_incl_apply (y : N) : c.proj (c.incl y) = y :=
  LinearMap.congr_fun c.proj_comp_incl y

@[simp]
theorem dM_incl_apply (y : N) : dM (c.incl y) = c.incl (dN y) :=
  LinearMap.congr_fun c.dM_comp_incl y

@[simp]
theorem proj_dM_apply (x : M) : c.proj (dM x) = dN (c.proj x) :=
  LinearMap.congr_fun c.proj_comp_dM x

/-- The idempotent `incl ∘ proj` of a contraction is the complement of `dM h + h dM`. -/
theorem incl_comp_proj : c.incl ∘ₗ c.proj = LinearMap.id - (dM ∘ₗ c.homotopy + c.homotopy ∘ₗ dM) :=
  by rw [c.dM_comp_homotopy_add_homotopy_comp_dM, sub_sub_cancel]

theorem incl_comp_proj_assoc (f : P →ₗ[R] M) :
    c.incl ∘ₗ c.proj ∘ₗ f = f - dM ∘ₗ c.homotopy ∘ₗ f - c.homotopy ∘ₗ dM ∘ₗ f := by
  rw [← LinearMap.comp_assoc, c.incl_comp_proj, LinearMap.sub_comp, LinearMap.id_comp,
    LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, sub_add_eq_sub_sub]

theorem incl_proj_apply (x : M) :
    c.incl (c.proj x) = x - dM (c.homotopy x) - c.homotopy (dM x) := by
  rw [← LinearMap.comp_apply, c.incl_comp_proj]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, sub_add_eq_sub_sub]

/-! ### The square of the differential of the retract -/

/-- The square of `dN` is the compression `proj ∘ dM² ∘ incl` of the square of `dM` to the
retract. -/
theorem dN_comp_dN : dN ∘ₗ dN = c.proj ∘ₗ dM ∘ₗ dM ∘ₗ c.incl := by
  rw [c.dM_comp_incl, c.dM_comp_incl_assoc, c.proj_comp_incl_assoc]

include c in
/-- If `dM` squares to zero, so does the endomorphism of the retract. -/
theorem dN_comp_dN_eq_zero (h : dM ∘ₗ dM = 0) : dN ∘ₗ dN = 0 := by
  rw [c.dN_comp_dN, ← LinearMap.comp_assoc c.incl dM dM, h, LinearMap.zero_comp,
    LinearMap.comp_zero]

/-- The endomorphism of the retract has the degree of `dM` when the inclusion and projection have
degree zero, since it is the compression `proj ∘ dM ∘ incl`. -/
theorem isHomogeneous_dN {ι σM σN : Type*} [AddMonoid ι] [SetLike σM M] [SetLike σN N]
    {𝒜 : ι → σM} {ℬ : ι → σN} {q : ι} (hdM : LinearMap.IsHomogeneous dM 𝒜 𝒜 q)
    (hincl : LinearMap.IsHomogeneous c.incl ℬ 𝒜 0)
    (hproj : LinearMap.IsHomogeneous c.proj 𝒜 ℬ 0) :
    LinearMap.IsHomogeneous dN ℬ ℬ q := by
  have h : dN = c.proj ∘ₗ dM ∘ₗ c.incl := by
    rw [← LinearMap.comp_assoc, c.proj_comp_dM, LinearMap.comp_assoc, c.proj_comp_incl,
      LinearMap.comp_id]
  rw [h]
  simpa only [zero_add, add_zero] using hproj.comp (hdM.comp hincl)

/-! ### Components relative to families of endomorphisms -/

section Components

variable {I : Type*} {eM : I → Module.End R M} {eN : I → Module.End R N}
  (hincl : ∀ k, c.incl ∘ₗ eN k = eM k ∘ₗ c.incl) (hproj : ∀ k, eN k ∘ₗ c.proj = c.proj ∘ₗ eM k)
include hincl hproj

/-- The components of the compression `p f i` of an endomorphism `f` of `M` are the compressions
of the components of `f`, when the inclusion and the projection intertwine the two families. -/
theorem comp_proj_comp_comp_incl_comp (f : Module.End R M) (i j : I) :
    eN j ∘ₗ (c.proj ∘ₗ f ∘ₗ c.incl) ∘ₗ eN i = c.proj ∘ₗ (eM j * f * eM i) ∘ₗ c.incl := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  simp only [LinearMap.comp_assoc, hincl]
  rw [← LinearMap.comp_assoc, hproj, LinearMap.comp_assoc]

/-- If the differential `dM` is diagonal, so is the differential `dN = p dM i` of the retract. -/
theorem comp_dN_eq_dN_comp (hdM : ∀ k, Commute (eM k) dM) (k : I) :
    eN k ∘ₗ dN = dN ∘ₗ eN k := by
  have hdN : dN = c.proj ∘ₗ dM ∘ₗ c.incl := by
    rw [← LinearMap.comp_assoc, c.proj_comp_dM, LinearMap.comp_assoc, c.proj_comp_incl,
      LinearMap.comp_id]
  have hd : eM k ∘ₗ dM = dM ∘ₗ eM k := by
    rw [← Module.End.mul_eq_comp, (hdM k).eq, Module.End.mul_eq_comp]
  rw [hdN, ← LinearMap.comp_assoc, hproj, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.comp_assoc, hincl, ← LinearMap.comp_assoc c.incl dM (eM k), hd,
    LinearMap.comp_assoc]

end Components

end LinearContraction

/-- A **special contraction** of `(M, dM)` onto `(N, dN)`: maps `incl`, `proj` commuting with
the endomorphisms, with `proj ∘ incl = 1`, and a homotopy `h` with `dM h + h dM = 1 - incl ∘ proj`
satisfying the side conditions `h ∘ incl = 0`, `proj ∘ h = 0` and `h ∘ h = 0`.  When `dM` squares
to zero (so `dN` does too, by `dN_comp_dN_eq_zero`) this is a strong deformation retract of
differential modules; for general endomorphisms it is the analogous contraction data. -/
@[ext]
structure LinearSpecialContraction (dM : Module.End R M) (dN : Module.End R N)
    extends LinearContraction dM dN where
  /-- the homotopy annihilates the inclusion -/
  homotopy_comp_incl : homotopy ∘ₗ incl = 0
  /-- the projection annihilates the homotopy -/
  proj_comp_homotopy : proj ∘ₗ homotopy = 0
  /-- the homotopy squares to zero -/
  homotopy_comp_homotopy : homotopy ∘ₗ homotopy = 0

namespace LinearSpecialContraction

attribute [simp] homotopy_comp_incl proj_comp_homotopy homotopy_comp_homotopy

variable {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  {P : Type uP} [AddCommMonoid P] [Module R P]

/-! ### Reassociated forms

The defining equations, stated with an arbitrary further factor on the right, so that they can
rewrite inside right-associated compositions. -/

@[simp]
theorem homotopy_comp_incl_assoc (f : P →ₗ[R] N) : c.homotopy ∘ₗ c.incl ∘ₗ f = 0 := by
  rw [← LinearMap.comp_assoc, c.homotopy_comp_incl, LinearMap.zero_comp]

@[simp]
theorem proj_comp_homotopy_assoc (f : P →ₗ[R] M) : c.proj ∘ₗ c.homotopy ∘ₗ f = 0 := by
  rw [← LinearMap.comp_assoc, c.proj_comp_homotopy, LinearMap.zero_comp]

@[simp]
theorem homotopy_comp_homotopy_assoc (f : P →ₗ[R] M) : c.homotopy ∘ₗ c.homotopy ∘ₗ f = 0 := by
  rw [← LinearMap.comp_assoc, c.homotopy_comp_homotopy, LinearMap.zero_comp]

/-! ### Pointwise forms

The defining equations evaluated on elements. -/

@[simp]
theorem homotopy_incl_apply (y : N) : c.homotopy (c.incl y) = 0 :=
  LinearMap.congr_fun c.homotopy_comp_incl y

@[simp]
theorem proj_homotopy_apply (x : M) : c.proj (c.homotopy x) = 0 :=
  LinearMap.congr_fun c.proj_comp_homotopy x

@[simp]
theorem homotopy_homotopy_apply (x : M) : c.homotopy (c.homotopy x) = 0 :=
  LinearMap.congr_fun c.homotopy_comp_homotopy x

/-- In a special contraction, composing the homotopy with the differential and the homotopy
again recovers the homotopy. -/
@[simp]
theorem homotopy_comp_dM_comp_homotopy :
    c.homotopy ∘ₗ dM ∘ₗ c.homotopy = c.homotopy := by
  have h := congrArg (c.homotopy ∘ₗ ·) c.dM_comp_homotopy_add_homotopy_comp_dM
  simpa [LinearMap.comp_add, LinearMap.comp_sub, ← LinearMap.comp_assoc] using h

/-- The homotopy-differential-homotopy identity with a further factor on the right. -/
@[simp]
theorem homotopy_comp_dM_comp_homotopy_assoc (f : P →ₗ[R] M) :
    c.homotopy ∘ₗ dM ∘ₗ c.homotopy ∘ₗ f = c.homotopy ∘ₗ f := by
  simpa only [LinearMap.comp_assoc] using
    congrArg (· ∘ₗ f) c.homotopy_comp_dM_comp_homotopy

/-- The homotopy-differential-homotopy identity evaluated on an element. -/
@[simp]
theorem homotopy_dM_homotopy_apply (x : M) :
    c.homotopy (dM (c.homotopy x)) = c.homotopy x :=
  LinearMap.congr_fun c.homotopy_comp_dM_comp_homotopy x

/-- Every module with an endomorphism is a special contraction of itself, with zero homotopy.
This pins the orientation of the contracting equation: it has `1 - incl ∘ proj` on the right. -/
def refl (dM : Module.End R M) : LinearSpecialContraction dM dM where
  incl := LinearMap.id
  proj := LinearMap.id
  homotopy := 0
  dM_comp_incl := by simp
  proj_comp_dM := by simp
  proj_comp_incl := by simp
  dM_comp_homotopy_add_homotopy_comp_dM := by simp
  homotopy_comp_incl := by simp
  proj_comp_homotopy := by simp
  homotopy_comp_homotopy := by simp

/-- The identity contraction has the identity as inclusion. -/
@[simp] theorem refl_incl (dM : Module.End R M) : (refl dM).incl = LinearMap.id := (rfl)

/-- The identity contraction has the identity as projection. -/
@[simp] theorem refl_proj (dM : Module.End R M) : (refl dM).proj = LinearMap.id := (rfl)

/-- The identity contraction has zero homotopy. -/
@[simp] theorem refl_homotopy (dM : Module.End R M) : (refl dM).homotopy = 0 := (rfl)

/-- **A special contraction rescaled by a sign.** For a sign `u = ±1`, a special contraction of
`(M, dM)` onto `(N, dN)` gives one of `(M, u • dM)` onto `(N, u • dN)`, with the same inclusion and
projection and the homotopy `u • h`: the contracting equation is unchanged because `u² = 1`. -/
def unitsSMul (u : ℤˣ) : LinearSpecialContraction (u • dM) (u • dN) where
  incl := c.incl
  proj := c.proj
  homotopy := u • c.homotopy
  dM_comp_incl := by rw [LinearMap.smul_comp, LinearMap.comp_smul, c.dM_comp_incl]
  proj_comp_dM := by rw [LinearMap.smul_comp, LinearMap.comp_smul, c.proj_comp_dM]
  proj_comp_incl := c.proj_comp_incl
  dM_comp_homotopy_add_homotopy_comp_dM := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, Int.units_mul_self, one_smul]
    exact c.dM_comp_homotopy_add_homotopy_comp_dM
  homotopy_comp_incl := by rw [LinearMap.smul_comp, c.homotopy_comp_incl, smul_zero]
  proj_comp_homotopy := by rw [LinearMap.comp_smul, c.proj_comp_homotopy, smul_zero]
  homotopy_comp_homotopy := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, c.homotopy_comp_homotopy, smul_zero, smul_zero]

/-- The contraction rescaled by a sign keeps the inclusion. -/
@[simp] theorem unitsSMul_incl (u : ℤˣ) : (c.unitsSMul u).incl = c.incl := (rfl)

/-- The contraction rescaled by a sign keeps the projection. -/
@[simp] theorem unitsSMul_proj (u : ℤˣ) : (c.unitsSMul u).proj = c.proj := (rfl)

/-- The contraction rescaled by a sign `u` has the homotopy `u • h`. -/
@[simp] theorem unitsSMul_homotopy (u : ℤˣ) : (c.unitsSMul u).homotopy = u • c.homotopy := (rfl)

section Copy

variable {dM' : Module.End R M} {dN' : Module.End R N}
  (incl' : N →ₗ[R] M) (proj' : M →ₗ[R] N) (homotopy' : Module.End R M)
  (hdM : dM = dM') (hdN : dN = dN')
  (hi : c.incl = incl') (hp : c.proj = proj') (hh : c.homotopy = homotopy')

/-- Rebuild a special contraction with definitionally replaced differentials and maps. -/
def copy : LinearSpecialContraction dM' dN' where
  incl := incl'; proj := proj'; homotopy := homotopy'
  dM_comp_incl := by subst hdM hdN hi; exact c.dM_comp_incl
  proj_comp_dM := by subst hdM hdN hp; exact c.proj_comp_dM
  proj_comp_incl := by subst hi hp; exact c.proj_comp_incl
  dM_comp_homotopy_add_homotopy_comp_dM := by
    subst hdM hi hp hh; exact c.dM_comp_homotopy_add_homotopy_comp_dM
  homotopy_comp_incl := by subst hi hh; exact c.homotopy_comp_incl
  proj_comp_homotopy := by subst hp hh; exact c.proj_comp_homotopy
  homotopy_comp_homotopy := by subst hh; exact c.homotopy_comp_homotopy

/-- The inclusion of a copied special contraction is the supplied map. -/
@[simp] theorem copy_incl : (c.copy incl' proj' homotopy' hdM hdN hi hp hh).incl = incl' := (rfl)

/-- The projection of a copied special contraction is the supplied map. -/
@[simp] theorem copy_proj : (c.copy incl' proj' homotopy' hdM hdN hi hp hh).proj = proj' := (rfl)

/-- The homotopy of a copied special contraction is the supplied map. -/
@[simp] theorem copy_homotopy :
    (c.copy incl' proj' homotopy' hdM hdN hi hp hh).homotopy = homotopy' := (rfl)

end Copy

/-! ### Special contractions from a homotopy and coordinates on the retract -/

section OfHomotopy

variable {dM h : Module.End R M} {i₀ : N →ₗ[R] M} {p₀ : M →ₗ[R] N}

/-- The complement `1 - (dM h + h dM)`, evaluated. -/
private theorem ofHomotopy_complement_apply (z : M) :
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z = z - dM (h z) - h (dM z) := by
  simp [sub_sub]

variable (hd : dM ∘ₗ dM = 0) (hh : h ∘ₗ h = 0) (hhdh : h ∘ₗ dM ∘ₗ h = h)

include hd in
/-- The complement `1 - (dM h + h dM)` commutes with `dM`. -/
private theorem ofHomotopy_complement_d (z : M) :
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) (dM z) =
      dM ((LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z) := by
  have hdd (z : M) : dM (dM z) = 0 := congr($hd z)
  simp [hdd]

include hh hhdh in
/-- The complement `1 - (dM h + h dM)` kills the image of `h`. -/
private theorem ofHomotopy_complement_homotopy (z : M) :
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) (h z) = 0 := by
  have hhz : h (h z) = 0 := congr($hh z)
  have hhdhz : h (dM (h z)) = h z := congr($hhdh z)
  rw [ofHomotopy_complement_apply, hhz, hhdhz, map_zero, sub_zero, sub_self]

include hh hhdh in
/-- The homotopy kills the image of the complement `1 - (dM h + h dM)`. -/
private theorem ofHomotopy_homotopy_complement (z : M) :
    h ((LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z) = 0 := by
  have hhz : h (h (dM z)) = 0 := congr($hh (dM z))
  have hhdhz : h (dM (h z)) = h z := congr($hhdh z)
  rw [ofHomotopy_complement_apply, map_sub, map_sub, hhz, hhdhz, sub_self, sub_zero]

include hd hh hhdh in
/-- The complement `1 - (dM h + h dM)` is idempotent. -/
private theorem ofHomotopy_complement_complement (z : M) :
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M)
      ((LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z) =
      (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z := by
  rw [ofHomotopy_complement_apply ((LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z),
    ofHomotopy_homotopy_complement hh hhdh,
    ← ofHomotopy_complement_d hd, ofHomotopy_homotopy_complement hh hhdh, map_zero, sub_zero,
    sub_zero]

include hd in
/-- With `dM ∘ dM = 0`, the map `dM - dM h dM` is `1 - (dM h + h dM)` after `dM`. -/
private theorem ofHomotopy_sub_comp_comp_apply (z : M) :
    (dM - dM ∘ₗ h ∘ₗ dM) z = (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) (dM z) := by
  have hdd : dM (dM z) = 0 := congr($hd z)
  rw [ofHomotopy_complement_apply, hdd, map_zero, sub_zero, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]

include hd hh hhdh in
/-- If `1 - (dM h + h dM)` kills the part of its image off the retract, then it is unchanged by
first projecting its image to the retract. -/
private theorem ofHomotopy_complement_split
    (hsplit : (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) ∘ₗ (LinearMap.id - i₀ ∘ₗ p₀) ∘ₗ
      (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) = 0) (z : M) :
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M)
      (i₀ (p₀ ((LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z))) =
      (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM) : Module.End R M) z := by
  have h0 := LinearMap.congr_fun hsplit z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [LinearMap.sub_apply LinearMap.id (i₀ ∘ₗ p₀), LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, ofHomotopy_complement_complement hd hh hhdh, sub_eq_zero] at h0
  exact h0.symm

/-- **A special contraction from a homotopy and coordinates on the retract.** Let `dM` square to
zero and let `h` be a homotopy with `h ∘ h = 0` and `h ∘ dM ∘ h = h`, so that
`ψ = 1 - (dM h + h dM)` is an idempotent commuting with `dM`. Let `i₀ : N → M` and `p₀ : M → N`
be coordinates for a retract, with `p₀ ∘ i₀ = 1`, `h ∘ i₀ = 0` and `p₀ ∘ h = 0`, such that `ψ`
kills the part `ψ z - i₀ (p₀ (ψ z))` of its image off the retract. Then `dM` contracts onto the
compression `p₀ ∘ (dM - dM h dM) ∘ i₀`, with inclusion `ψ ∘ i₀`, projection `p₀ ∘ ψ` and
homotopy `h`.

This is the common shape of Gaussian elimination, where `i₀` and `p₀` are the inclusion of and the
restriction to the generators that are not cancelled. -/
def ofHomotopy (dM h : Module.End R M) (i₀ : N →ₗ[R] M) (p₀ : M →ₗ[R] N) (hd : dM ∘ₗ dM = 0)
    (hh : h ∘ₗ h = 0) (hhdh : h ∘ₗ dM ∘ₗ h = h) (hp₀i₀ : p₀ ∘ₗ i₀ = LinearMap.id)
    (hi₀ : h ∘ₗ i₀ = 0) (hp₀ : p₀ ∘ₗ h = 0)
    (hsplit : (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) ∘ₗ (LinearMap.id - i₀ ∘ₗ p₀) ∘ₗ
      (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) = 0) :
    LinearSpecialContraction dM (p₀ ∘ₗ (dM - dM ∘ₗ h ∘ₗ dM) ∘ₗ i₀) :=
  have hψ := ofHomotopy_complement_split hd hh hhdh hsplit
  have hdN := ofHomotopy_sub_comp_comp_apply (h := h) hd
  { incl := (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) ∘ₗ i₀
    proj := p₀ ∘ₗ (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM))
    homotopy := h
    dM_comp_incl := by
      refine LinearMap.ext fun w ↦ ?_
      simp only [LinearMap.comp_apply]
      rw [hdN, hψ, ofHomotopy_complement_d hd]
    proj_comp_dM := by
      refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply]
      rw [hdN, ofHomotopy_complement_d hd, ofHomotopy_complement_d hd, hψ]
    proj_comp_incl := by
      refine LinearMap.ext fun w ↦ ?_
      have hiw : h (i₀ w) = 0 := congr($hi₀ w)
      have hpw : p₀ (h (dM (i₀ w))) = 0 := congr($hp₀ (dM (i₀ w)))
      have hpi : p₀ (i₀ w) = w := congr($hp₀i₀ w)
      simp only [LinearMap.comp_apply]
      rw [ofHomotopy_complement_complement hd hh hhdh, ofHomotopy_complement_apply, hiw, map_zero,
        sub_zero, map_sub, hpw, hpi, sub_zero, LinearMap.id_apply]
    dM_comp_homotopy_add_homotopy_comp_dM := by
      refine LinearMap.ext fun z ↦ ?_
      rw [LinearMap.sub_apply LinearMap.id, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hψ, ofHomotopy_complement_apply, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      abel
    homotopy_comp_incl := by
      refine LinearMap.ext fun w ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ofHomotopy_homotopy_complement hh hhdh,
        LinearMap.zero_apply]
    proj_comp_homotopy := by
      refine LinearMap.ext fun z ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ofHomotopy_complement_homotopy hh hhdh,
        map_zero, LinearMap.zero_apply]
    homotopy_comp_homotopy := hh }

variable (hp₀i₀ : p₀ ∘ₗ i₀ = LinearMap.id) (hi₀ : h ∘ₗ i₀ = 0) (hp₀ : p₀ ∘ₗ h = 0)
  (hsplit : (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) ∘ₗ (LinearMap.id - i₀ ∘ₗ p₀) ∘ₗ
    (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) = 0)

/-- The inclusion of `LinearSpecialContraction.ofHomotopy` is `(1 - (dM h + h dM)) ∘ i₀`. -/
@[simp]
theorem ofHomotopy_incl :
    (ofHomotopy dM h i₀ p₀ hd hh hhdh hp₀i₀ hi₀ hp₀ hsplit).incl =
      (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) ∘ₗ i₀ :=
  (rfl)

/-- The projection of `LinearSpecialContraction.ofHomotopy` is `p₀ ∘ (1 - (dM h + h dM))`. -/
@[simp]
theorem ofHomotopy_proj :
    (ofHomotopy dM h i₀ p₀ hd hh hhdh hp₀i₀ hi₀ hp₀ hsplit).proj =
      p₀ ∘ₗ (LinearMap.id - (dM ∘ₗ h + h ∘ₗ dM)) :=
  (rfl)

/-- The homotopy of `LinearSpecialContraction.ofHomotopy` is the given homotopy. -/
@[simp]
theorem ofHomotopy_homotopy :
    (ofHomotopy dM h i₀ p₀ hd hh hhdh hp₀i₀ hi₀ hp₀ hsplit).homotopy = h :=
  (rfl)

end OfHomotopy

end LinearSpecialContraction

end TauCeti
