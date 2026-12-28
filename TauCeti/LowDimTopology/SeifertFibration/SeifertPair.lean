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
the boundary torus `∂N`, `s` a *section class* (`s · h = 1`) and `m` the meridian of `N`. Then
`m = α s + β h` for integers `α`, `β`, the **Seifert pair** of the core of `N` relative to `s`
(Neumann–Raymond). On an oriented free `ℤ`-module of rank two the pair is read off from
intersection numbers, `α = m · h` and `β = s · m` (`Orientation.seifertPair`,
`Orientation.eq_seifertPair_smul_add_smul`), and replacing `s` by `s + n h` replaces `β` by
`β - n α` (`Orientation.seifertPair_add_smul`), so `β mod α` does not depend on the section
class.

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
those of `V(p + k q, q)` (`TauCeti.SolidTorus.comap_twist_fiberSetoid`), and the reflection
`(z, w) ↦ (conj z, w)` carries them onto those of `V(-p, q)`
(`TauCeti.SolidTorus.comap_conjDisc_fiberSetoid`). Hence `V(p, q)` and `V(p', q)` are
fibre-preservingly homeomorphic whenever `p' ≡ ±p (mod q)`
(`TauCeti.SolidTorus.exists_comap_fiberSetoid_eq_of_modEq`). On the boundary torus the twist acts
on `H₁(∂V; ℤ)` by `(a, b) ↦ (a + k b, b)` in `(μ, λ)`-coordinates, preserving intersection numbers
and Seifert pairs, while the reflection acts by `(a, b) ↦ (-a, b)`, negating intersection numbers
and the second entry `β` of Seifert pairs.

## Main definitions

* `Orientation.seifertPair o m s h`: the pair `(m · h, s · m)`.

## Main results

* `Orientation.seifertPair_eq_iff`: for `s · h = 1`, the Seifert pair of `m` is `(α, β)` exactly
  when `m = α s + β h`.
* `Orientation.seifertPair_add_smul`: the change of section class.
* `TauCeti.SolidTorus.setOf_fiberSetoid_boundaryInclusion_one`: the fibre of `V(p, q)` through
  `(1, 1) ∈ ∂V` is the image of the `(p, q)` curve.
* `TauCeti.SolidTorus.intersectionForm_basis_zero_torusCurveClass`: `μ · (p μ + q λ) = q`.
* `TauCeti.SolidTorus.seifertPair_basis_zero_eq`: the Seifert pair of `μ` relative to a section
  class `σ` of `p μ + q λ` is `(q, -b)`, with `b` the `λ`-coordinate of `σ`.
* `TauCeti.SolidTorus.exists_seifertPair_basis_zero_eq_iff`: these pairs are exactly the pairs
  `(q, β)` with `β p ≡ 1 (mod q)`; for `0 < q` and `p` coprime to `q` they are the Seifert pairs
  of the core of `V(p, q)`.
* `TauCeti.SolidTorus.comap_twist_fiberSetoid`, `TauCeti.SolidTorus.comap_conjDisc_fiberSetoid`,
  `TauCeti.SolidTorus.exists_comap_fiberSetoid_eq_of_modEq`: fibre-preserving homeomorphisms
  between the models.
* `TauCeti.SolidTorus.seifertPair_singularHomologyMap_twist`: the twist preserves Seifert pairs.
* `TauCeti.SolidTorus.seifertPair_singularHomologyMap_conjDisc_neg`: the reflection negates the
  second entry of Seifert pairs.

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
fibred solid torus with fibre class `h` on its boundary torus and meridian `m`, it is the Seifert
pair of the core relative to `s`. -/
def seifertPair (m s h : M) : ℤ × ℤ :=
  (o.intersectionForm m h, o.intersectionForm s m)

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
(`TauCeti.FramedBoundaryTorus.coord_torusCurveClass`): `h = p μ + q λ`. (When `p` and `q` have a
common divisor `d > 1` and `q ≠ 0`, the curve runs `d` times along the fibre.) -/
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

/-- **The meridian meets the `(p, q)` curve `q` times.** On the boundary torus of the solid torus,
oriented by its framing (`μ · λ = 1`), the meridian `μ` and the class `p μ + q λ` have
intersection number `q`. For `0 < q` and `p` coprime to `q`, `p μ + q λ` is the fibre class `h` of
`V(p, q)`, and this says that the multiplicity `μ · h` of the core is `q`. -/
theorem intersectionForm_basis_zero_torusCurveClass (p q : ℤ) :
    framedBoundaryTorus.basis.orientation.intersectionForm (framedBoundaryTorus.basis 0)
      (torusCurveClass boundaryHomeomorph p q) = q := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- A class `σ = a μ + b λ` on the boundary torus is a section class of the class `h = p μ + q λ`
(the fibre class of `V(p, q)` when `0 < q` and `p` is coprime to `q`), that is `σ · h = 1`, exactly
when `a q - b p = 1`. -/
theorem intersectionForm_torusCurveClass_eq_one_iff (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm σ
        (torusCurveClass boundaryHomeomorph p q) = 1 ↔
      (framedBoundaryTorus.coord σ).1 * q - (framedBoundaryTorus.coord σ).2 * p = 1 := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- **The Seifert pair of the core of `V(p, q)`.** For a section class `σ = a μ + b λ` of the class
`h = p μ + q λ` (`a q - b p = 1`), the meridian is `μ = q σ - b h`: the Seifert pair of `μ`
relative to `σ` is `(q, -b)`. For `0 < q` and `p` coprime to `q`, `h` is the fibre class of
`V(p, q)`, and this is the Seifert pair of its core. -/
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

/-! ### Fibre-preserving homeomorphisms between the models -/

/-- **The twist is fibre preserving.** The twist `(z, w) ↦ (z wᵏ, w)` carries two points into the
same fibre of `V(p + k q, q)` exactly when they lie in the same fibre of `V(p, q)`. -/
@[simp]
theorem fiberSetoid_twist_iff (k p q : ℤ) {a b : SolidTorus} :
    fiberSetoid (p + k * q) q (twist k a) (twist k b) ↔ fiberSetoid p q a b := by
  simp only [fiberSetoid_iff, coe_twist_apply_fst, twist_apply_snd]
  refine exists_congr fun t ↦ and_congr_left fun h₂ ↦ ?_
  rw [← h₂]
  have : ((t ^ (p + k * q) : Circle) : ℂ) * ((a.1 : ℂ) * ((a.2 ^ k : Circle) : ℂ)) =
      ((t ^ p : Circle) : ℂ) * a.1 * (((t ^ q * a.2) ^ k : Circle) : ℂ) := by
    simp only [zpow_add, mul_comm k q, zpow_mul, mul_zpow, Circle.coe_mul]
    ring
  rw [this, mul_left_inj' (Circle.coe_ne_zero _)]

/-- The twist `(z, w) ↦ (z wᵏ, w)` pulls the fibres of `V(p + k q, q)` back to those of
`V(p, q)`. -/
theorem comap_twist_fiberSetoid (k p q : ℤ) :
    (fiberSetoid (p + k * q) q).comap (twist k) = fiberSetoid p q :=
  Setoid.ext fun _ _ ↦ fiberSetoid_twist_iff k p q

/-- **The reflection of the disc is fibre preserving.** The reflection `(z, w) ↦ (conj z, w)`
carries two points into the same fibre of `V(-p, q)` exactly when they lie in the same fibre of
`V(p, q)`. -/
@[simp]
theorem fiberSetoid_conjDisc_iff (p q : ℤ) {a b : SolidTorus} :
    fiberSetoid (-p) q (conjDisc a) (conjDisc b) ↔ fiberSetoid p q a b := by
  simp only [fiberSetoid_iff, coe_conjDisc_fst, conjDisc_snd]
  refine exists_congr fun t ↦ and_congr_left fun _ ↦ ?_
  rw [zpow_neg, Circle.coe_inv_eq_conj, ← map_mul, (RingHom.injective _).eq_iff]

/-- The reflection `(z, w) ↦ (conj z, w)` pulls the fibres of `V(-p, q)` back to those of
`V(p, q)`. -/
theorem comap_conjDisc_fiberSetoid (p q : ℤ) :
    (fiberSetoid (-p) q).comap conjDisc = fiberSetoid p q :=
  Setoid.ext fun _ _ ↦ fiberSetoid_conjDisc_iff p q

/-- **Fibre-preserving homeomorphisms between the models.** If `p' ≡ p` or `p' ≡ -p (mod q)`, a
homeomorphism of the solid torus carries the fibres of `V(p, q)` onto those of `V(p', q)`: a twist,
preceded in the second case by the reflection of the disc. -/
theorem exists_comap_fiberSetoid_eq_of_modEq {p p' q : ℤ}
    (h : p' ≡ p [ZMOD q] ∨ p' ≡ -p [ZMOD q]) :
    ∃ φ : SolidTorus ≃ₜ SolidTorus, (fiberSetoid p' q).comap φ = fiberSetoid p q := by
  rcases h with h | h <;> obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h.symm
  · refine ⟨twist k, ?_⟩
    rw [show p' = p + k * q by linear_combination hk, comap_twist_fiberSetoid]
  · refine ⟨conjDisc.trans (twist k), Setoid.ext fun a b ↦ ?_⟩
    rw [show p' = -p + k * q by linear_combination hk, Setoid.comap_rel, Homeomorph.trans_apply,
      Homeomorph.trans_apply, fiberSetoid_twist_iff, fiberSetoid_conjDisc_iff]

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
  rw [seifertPair_basis_zero_eq]
  refine (seifertPair_basis_zero_eq _ _ _).trans ?_
  conv_lhs =>
    rw [eq_torusCurveClass_coord boundaryHomeomorph σ, singularHomologyMap_twist_torusCurveClass]
  simp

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
  rw [seifertPair_basis_zero_eq]
  refine (seifertPair_basis_zero_eq _ _ _).trans ?_
  conv_lhs =>
    rw [eq_torusCurveClass_coord boundaryHomeomorph (-σ),
      singularHomologyMap_conjDisc_torusCurveClass]
  simp

end SolidTorus

end TauCeti
