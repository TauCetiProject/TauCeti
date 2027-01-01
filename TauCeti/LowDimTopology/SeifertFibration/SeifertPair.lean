/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.SolidTorusNeighborhood.BoundaryTorus

/-!
# Seifert pairs of fibred solid tori

Let `N` be a fibred solid torus around a fibre of a Seifert fibration, `h` the class of a fibre on
the boundary torus `∂N`, `s` a *section class* (`s · h = 1`) and `m` the meridian of `N`, oriented
so that `m · h > 0`. Then `m = α s + β h` for integers `α`, `β`, the **Seifert pair** of the core
of `N` relative to `s` (Neumann–Raymond), and `α > 0` is the multiplicity of the core. On an
oriented free `ℤ`-module of rank two the pair is read off from intersection numbers, `α = m · h`
and `β = s · m` (`Orientation.seifertPair`, `Orientation.eq_seifertPair_smul_add_smul`), and
replacing `s` by `s + n h` replaces `β` by `β - n α` (`Orientation.seifertPair_add_smul`), so
`β mod α` does not depend on the section class.

For the model `V(p, q)` (`TauCeti.SolidTorus.fiberSetoid p q`) this file computes the pair. The
boundary torus `∂V = ∂D² × S¹` of the solid torus is framed by its meridian `μ = ∂D² × {1}` and
its longitude `λ = {1} × S¹` (`TauCeti.SolidTorus.framedBoundaryTorus`) and oriented so that
`μ · λ = 1`. The fibre of `V(p, q)` through the point `(1, 1)` of `∂V` is the image of the
`(p, q)` curve (`TauCeti.SolidTorus.setOf_fiberSetoid_boundaryInclusion_one`). When `0 < q` and
`p` is coprime to `q`, the standing hypotheses of the model, that curve runs once along the fibre,
so the fibre class is `h = p μ + q λ`; the results below are stated for the class
`p μ + q λ` and arbitrary `p`, `q`, and are about the fibre class under these hypotheses.
For a section class `σ = a μ + b λ` of `p μ + q λ`, that is `a q - b p = 1`, the Seifert pair of
the meridian `μ` is `(q, -b)` (`TauCeti.SolidTorus.seifertPair_basis_zero_eq`): for `0 < q` and
`p` coprime to `q`, the multiplicity of the core is `q`, and `β p ≡ 1 (mod q)`. Conversely every
pair `(q, β)` with `β p ≡ 1 (mod q)` occurs for some section class
(`TauCeti.SolidTorus.exists_seifertPair_basis_zero_eq_iff`).

Finally, the twist `(z, w) ↦ (z wᵏ, w)` of the solid torus carries the fibres of `V(p, q)` onto
those of `V(p + k q, q)`, and the reflection `(z, w) ↦ (conj z, w)` carries them onto those of
`V(-p, q)` (`TauCeti/LowDimTopology/SeifertFibration/ModelHomeomorph.lean`). On the boundary torus
the twist acts on `H₁(∂V; ℤ)` by `(a, b) ↦ (a + k b, b)` in `(μ, λ)`-coordinates, preserving
intersection numbers and Seifert pairs, while the reflection acts by `(a, b) ↦ (-a, b)`, negating
intersection numbers. So if `σ` is a section class of the fibre class of `V(p, q)`, it is the
reflected class of `-σ` that is a section class of the fibre class of `V(-p, q)`, and relative to
it the Seifert pair `(α, β)` of the meridian `μ` becomes `(α, -β)`.

## Main definitions

* `Orientation.seifertPair o m s h`: the pair `(m · h, s · m)`.
* `Orientation.sectionBasis`: for `s · h = 1`, the positively oriented basis `(s, h)`, in which
  the coordinates of a class are its Seifert pair.

## Main results

* `Orientation.seifertPair_eq_iff`: for `s · h = 1`, the Seifert pair of `m` is `(α, β)` exactly
  when `m = α s + β h`.
* `Orientation.seifertPair_add_smul`: the change of section class.
* `Orientation.map_eq_iff_intersectionForm_eq_one`: a linear equivalence carries `o` to `o'`
  exactly when it carries a pair with `s · h = 1` to a pair with intersection number one for `o'`.
* `Orientation.seifertPair_neg_neg_neg`: reversing the fibre, and with it the signs of `m` and `s`,
  does not change the pair.
* `Orientation.seifertPair_neg_orientation_neg_neg`: reversing the orientation and simultaneously
  replacing `m` and `s` by `-m` and `-s` turns the pair `(α, β)` into `(α, -β)`.
* `TauCeti.SolidTorus.setOf_fiberSetoid_boundaryInclusion_one`: the fibre of `V(p, q)` through
  `(1, 1) ∈ ∂V` is the image of the `(p, q)` curve.
* `TauCeti.SolidTorus.seifertPair_basis_zero_eq`: the Seifert pair of `μ` relative to a section
  class `σ` of `p μ + q λ` is `(q, -b)`, with `b` the `λ`-coordinate of `σ`.
* `TauCeti.SolidTorus.exists_seifertPair_basis_zero_eq_iff`: these pairs are exactly the pairs
  `(q, β)` with `β p ≡ 1 (mod q)`; for `0 < q` and `p` coprime to `q` they are the Seifert pairs
  of the core of `V(p, q)`.
* `TauCeti.SolidTorus.seifertPair_singularHomologyMap_twist`: the twist preserves Seifert pairs.
* `TauCeti.SolidTorus.seifertPair_singularHomologyMap_conjDisc_neg`: if the Seifert pair of `μ`
  relative to `σ` is `(α, β)`, its Seifert pair relative to the reflected class of `-σ` is
  `(α, -β)`.

## References

* W. D. Neumann, F. Raymond, *Seifert manifolds, plumbing, μ-invariant and orientation reversing
  maps*, in Algebraic and Geometric Topology, Lecture Notes in Math. 664 (1978), 163–196, for the
  convention `m = α s + β h`.
* M. Jankins, W. D. Neumann, *Lectures on Seifert manifolds*, Brandeis Lecture Notes 2 (1983),
  Section 1.
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), Section 3.
-/

public section

noncomputable section

open Set

namespace Orientation

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  (o : Orientation ℤ M (Fin 2))

/-- The **Seifert pair** `(α, β) = (m · h, s · m)` of a class `m` relative to a class `s`, for the
intersection form of `o`. When `s` is a section class of `h`, that is `s · h = 1`, these are the
coordinates of `m = α s + β h` in the basis `(s, h)` (`Orientation.seifertPair_eq_iff`). For a
fibred solid torus with fibre class `h` on its boundary torus and meridian `m`, oriented so that
`m · h > 0`, it is the Seifert pair of the core relative to `s`, and `α = m · h` is the
multiplicity of the core. -/
def seifertPair (m s h : M) : ℤ × ℤ :=
  (o.intersectionForm m h, o.intersectionForm s m)

/-- The Seifert pair of `m` relative to `s` is `(m · h, s · m)`. -/
theorem seifertPair_def (m s h : M) :
    o.seifertPair m s h = (o.intersectionForm m h, o.intersectionForm s m) :=
  (rfl)

/-- The first entry of the Seifert pair of `m` is `m · h`. -/
@[simp]
theorem seifertPair_fst (m s h : M) : (o.seifertPair m s h).1 = o.intersectionForm m h :=
  (rfl)

/-- The second entry of the Seifert pair of `m` relative to `s` is `s · m`. -/
@[simp]
theorem seifertPair_snd (m s h : M) : (o.seifertPair m s h).2 = o.intersectionForm s m :=
  (rfl)

/-- **A class in the basis of a section class and the fibre.** If `s · h = 1`, then
`m = α s + β h` for the Seifert pair `(α, β)` of `m` relative to `s`. -/
theorem eq_seifertPair_smul_add_smul {s h : M} (hsh : o.intersectionForm s h = 1) (m : M) :
    m = (o.seifertPair m s h).1 • s + (o.seifertPair m s h).2 • h := by
  simpa [hsh, o.intersectionForm_swap m s, sub_eq_add_neg] using
    o.intersectionForm_smul_eq_sub s h m

/-- **Characterization of the Seifert pair.** If `s · h = 1`, the Seifert pair of `m` relative to
`s` is `(α, β)` exactly when `m = α s + β h`. -/
theorem seifertPair_eq_iff {m s h : M} (hsh : o.intersectionForm s h = 1) {α β : ℤ} :
    o.seifertPair m s h = (α, β) ↔ m = α • s + β • h := by
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have := o.eq_seifertPair_smul_add_smul hsh m
    rwa [H] at this
  · subst H
    simp [seifertPair, hsh]

variable {o} in
/-- **The basis of a section class and the fibre.** If `s · h = 1`, then `(s, h)` is a basis of
`M`. The coordinates of a class `m` in it are its Seifert pair relative to `s`
(`Orientation.sectionBasis_repr_zero`, `Orientation.sectionBasis_repr_one`), and its orientation
is `o` (`Orientation.orientation_sectionBasis`). -/
def sectionBasis {s h : M} (hsh : o.intersectionForm s h = 1) : Module.Basis (Fin 2) ℤ M :=
  .mk (v := ![s, h])
    (LinearIndependent.pair_iff.2 fun a b hab ↦ by
      have ha := congrArg (fun x ↦ o.intersectionForm x h) hab
      have hb := congrArg (o.intersectionForm s) hab
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hsh,
        intersectionForm_self, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_zero,
        LinearMap.zero_apply] at ha hb
      exact ⟨ha, hb⟩)
    fun m _ ↦ by
      -- The Seifert pair decomposition is stated for the canonical `ℤ`-module structure.
      obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      exact ⟨_, _, (o.eq_seifertPair_smul_add_smul hsh m).symm⟩

section sectionBasis

variable {o} {s h : M} (hsh : o.intersectionForm s h = 1)

/-- The first vector of the basis of a section class and the fibre is the section class. -/
@[simp]
theorem sectionBasis_zero : sectionBasis hsh 0 = s := by
  simp [sectionBasis]

/-- The second vector of the basis of a section class and the fibre is the fibre class. -/
@[simp]
theorem sectionBasis_one : sectionBasis hsh 1 = h := by
  simp [sectionBasis]

/-- The coordinates of `m` in the basis `(s, h)` are its Seifert pair `(m · h, s · m)`. -/
theorem sectionBasis_repr_apply (m : M) (i : Fin 2) :
    (sectionBasis hsh).repr m i = ![(o.seifertPair m s h).1, (o.seifertPair m s h).2] i :=
  (sectionBasis hsh).repr_apply_eq (fun m ↦ ![(o.seifertPair m s h).1, (o.seifertPair m s h).2])
    (fun x y ↦ by ext i; fin_cases i <;> simp) (fun c x ↦ by ext i; fin_cases i <;> simp)
    (fun i ↦ by ext j; fin_cases i <;> fin_cases j <;> simp [hsh]) m i

/-- The first coordinate of `m` in the basis `(s, h)` is the multiplicity `m · h` of its Seifert
pair. -/
@[simp]
theorem sectionBasis_repr_zero (m : M) :
    (sectionBasis hsh).repr m 0 = (o.seifertPair m s h).1 := by
  simp [sectionBasis_repr_apply]

/-- The second coordinate of `m` in the basis `(s, h)` is the second entry `s · m` of its Seifert
pair. -/
@[simp]
theorem sectionBasis_repr_one (m : M) :
    (sectionBasis hsh).repr m 1 = (o.seifertPair m s h).2 := by
  simp [sectionBasis_repr_apply]

/-- The basis of a section class and the fibre is positively oriented. -/
@[simp]
theorem orientation_sectionBasis : (sectionBasis hsh).orientation = o :=
  (o.orientation_eq_iff_intersectionForm_basis_eq_one _).2 (by simpa using hsh)

end sectionBasis

/-- **An orientation is detected by a section class.** If `s · h = 1` for `o`, a linear
equivalence `f : M ≃ N` carries `o` to an orientation `o'` of `N` exactly when `f s · f h = 1` for
`o'`. -/
theorem map_eq_iff_intersectionForm_eq_one (f : M ≃ₗ[ℤ] N) {s h : M}
    (hsh : o.intersectionForm s h = 1) (o' : Orientation ℤ N (Fin 2)) :
    o.map (Fin 2) f = o' ↔ o'.intersectionForm (f s) (f h) = 1 := by
  rw [← orientation_sectionBasis hsh, ← Module.Basis.orientation_map,
    o'.orientation_eq_iff_intersectionForm_basis_eq_one]
  simp

/-- **Change of section class.** Replacing the section class `s` by `s + n h` keeps `α` and
replaces `β` by `β - n α`. -/
@[simp]
theorem seifertPair_add_smul (m s h : M) (n : ℤ) :
    o.seifertPair m (s + n • h) h =
      ((o.seifertPair m s h).1, (o.seifertPair m s h).2 - n * (o.seifertPair m s h).1) := by
  simp [seifertPair, o.intersectionForm_swap h m, sub_eq_add_neg]

/-- **Naturality.** A linear equivalence `f : M ≃ N` carries Seifert pairs for `o` to Seifert pairs
for the transported orientation. -/
@[simp]
theorem seifertPair_map (f : M ≃ₗ[ℤ] N) (m s h : M) :
    (o.map (Fin 2) f).seifertPair (f m) (f s) (f h) = o.seifertPair m s h := by
  simp [seifertPair]

/-- **Reversing the fibre.** Replacing the fibre class `h` by `-h` replaces the section class `s` by
`-s` and the meridian `m` by `-m`, since `s · h = 1` and `m · h > 0`. The Seifert pair does not
change, so it does not depend on the choice of an orientation of the fibre. -/
@[simp]
theorem seifertPair_neg_neg_neg (m s h : M) :
    o.seifertPair (-m) (-s) (-h) = o.seifertPair m s h := by
  simp [seifertPair]

/-- **Reversing the orientation** negates both entries of the Seifert pair of `m` relative to `s`.
For the pair of the core of a fibred solid torus the signs of `m` and `s` have to be changed as
well (`Orientation.seifertPair_neg_orientation_neg_neg`). -/
@[simp]
theorem seifertPair_neg_orientation (m s h : M) :
    (-o).seifertPair m s h = -o.seifertPair m s h := by
  simp [seifertPair]

/-- **The Seifert pair for the reversed orientation.** After reversing the orientation, `-s` is the
section class and `-m` the meridian with the correct sign: `(-s) · h` and `(-m) · h` for `-o` are
`s · h` and `m · h` for `o`. The Seifert pair `(α, β)` becomes `(α, -β)`. -/
theorem seifertPair_neg_orientation_neg_neg (m s h : M) :
    (-o).seifertPair (-m) (-s) h = ((o.seifertPair m s h).1, -(o.seifertPair m s h).2) := by
  simp [seifertPair]

end Orientation

namespace TauCeti

open FramedBoundaryTorus

namespace SolidTorus

/-! ### The fibres on the boundary torus -/

/-- **The fibres of `V(p, q)` on the boundary torus.** The fibre of `V(p, q)` through the point
`(1, 1)` of the boundary torus is the image of the `(p, q)` curve
`t ↦ (exp (2πipt), exp (2πiqt))`. When `0 < q` and `p` is coprime to `q`, this curve runs once
along the fibre in the direction of the circle action, so the fibre class in `H₁(∂V; ℤ)` is
`torusCurveClass boundaryHomeomorph p q`, of coordinates `(p, q)`
(`TauCeti.FramedBoundaryTorus.coord_torusCurveClass`): `h = p μ + q λ`. (When `p` and `q` have
greatest common divisor `d > 1`, the curve runs `d` times along the fibre.) -/
theorem setOf_fiberSetoid_boundaryInclusion_one (p q : ℤ) :
    {b | fiberSetoid p q (boundaryInclusion 1) b} =
      boundaryInclusion '' range (torusCurve p q) := by
  ext b
  simp only [mem_ofPred_eq, fiberSetoid_iff, mem_image, mem_range, exists_exists_eq_and,
    torusCurve_eq_zpow, coe_boundaryInclusion_fst, boundaryInclusion_snd, Prod.fst_one,
    Prod.snd_one, Circle.coe_one, mul_one]
  constructor
  · rintro ⟨t, h₁, h₂⟩
    obtain ⟨s, rfl⟩ := unitToCircle_surjective t
    exact ⟨s, Prod.ext (Subtype.ext (by simpa using h₁)) (by simpa using h₂)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨unitToCircle s, by simp, by simp⟩

/-! ### The Seifert pairs of the core -/

/-- **The Seifert pair of the core of `V(p, q)`.** For a section class `σ = a μ + b λ` of the class
`h = p μ + q λ` (`a q - b p = 1`), the meridian is `μ = q σ - b h`: the Seifert pair of `μ`
relative to `σ` is `(q, -b)`. For `0 < q` and `p` coprime to `q`, `h` is the fibre class of
`V(p, q)`, and this is the Seifert pair of its core. -/
@[simp]
theorem seifertPair_basis_zero_eq (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
        (torusCurveClass boundaryHomeomorph p q) = (q, -(framedBoundaryTorus.coord σ).2) := by
  simp [Orientation.seifertPair, FramedBoundaryTorus.intersectionForm_eq_coord]

/-- **The Seifert pairs of the core of `V(p, q)`.** The pairs `(α, β)` that occur as Seifert pairs
of the meridian `μ` relative to a section class `σ` of the class `h = p μ + q λ` are exactly those
with `α = q` and `β p ≡ 1 (mod q)`. For `0 < q` and `p` coprime to `q`, `h` is the fibre class of
`V(p, q)`, so these are exactly the Seifert pairs of its core: the local invariant `β mod q` is
determined by `p`, and for `q = 1` every integer `β` occurs. -/
theorem exists_seifertPair_basis_zero_eq_iff (p q α β : ℤ) :
    (∃ σ : framedBoundaryTorus.H,
        framedBoundaryTorus.basis.orientation.intersectionForm σ
            (torusCurveClass boundaryHomeomorph p q) = 1 ∧
          framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
            (torusCurveClass boundaryHomeomorph p q) = (α, β)) ↔
      α = q ∧ β * p ≡ 1 [ZMOD q] := by
  simp only [intersectionForm_torusCurveClass_eq_one_iff, seifertPair_basis_zero_eq,
    Prod.mk.injEq, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨rfl, ⟨(framedBoundaryTorus.coord σ).1, by linear_combination -hσ⟩⟩
  · rintro ⟨rfl, a, ha⟩
    refine ⟨framedBoundaryTorus.coord.symm (a, -β), ?_, rfl, ?_⟩ <;>
      simp only [LinearEquiv.apply_symm_apply]
    · linear_combination -ha
    · simp

/-! ### The action on the boundary torus -/

/-- **The twist preserves Seifert pairs.** The image under the twist `(z, w) ↦ (z wᵏ, w)` of a
section class `σ` of `p μ + q λ` is a section class of `(p + k q) μ + q λ`
(`TauCeti.SolidTorus.intersectionForm_singularHomologyMap_twist`), relative to which the meridian
has the same Seifert pair. For `0 < q` and `p` coprime to `q` these are the fibre classes of
`V(p, q)` and `V(p + k q, q)`, and the Seifert pair of the core is unchanged. -/
theorem seifertPair_singularHomologyMap_twist (k p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0)
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap σ)
        (torusCurveClass boundaryHomeomorph (p + k * q) q) =
      framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
        (torusCurveClass boundaryHomeomorph p q) := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (seifertPair_basis_zero_eq _ _ _).trans ?_
  rw [coord_singularHomologyMap_twist, seifertPair_basis_zero_eq]

/-- **The reflection negates the local invariant.** If `σ` is a section class of `p μ + q λ`, the
image of `-σ` under the reflection `(z, w) ↦ (conj z, w)` is a section class of `-p μ + q λ`
(`TauCeti.SolidTorus.intersectionForm_singularHomologyMap_conjDisc`), relative to which the
Seifert pair `(α, β)` of the meridian becomes `(α, -β)`. For `0 < q` and `p` coprime to `q` these
are the fibre classes of `V(p, q)` and `V(-p, q)`, and this is the Seifert pair of the core. -/
theorem seifertPair_singularHomologyMap_conjDisc_neg (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0)
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap (-σ))
        (torusCurveClass boundaryHomeomorph (-p) q) =
      ((framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
          (torusCurveClass boundaryHomeomorph p q)).1,
        -(framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
          (torusCurveClass boundaryHomeomorph p q)).2) := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (seifertPair_basis_zero_eq _ _ _).trans ?_
  rw [coord_singularHomologyMap_conjDisc, seifertPair_basis_zero_eq, map_neg, Prod.snd_neg]

end SolidTorus

end TauCeti
