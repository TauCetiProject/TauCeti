/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Distance
public import TauCeti.LowDimTopology.DehnSurgery.Framing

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
`μ · λ = 1`. The fibre of `V(p, q)` through the point `(1, 1)` of `∂V` is traced by the `(p, q)`
curve (`TauCeti.SolidTorus.setOf_fiberSetoid_boundaryInclusion_one`), so its class is
`h = p μ + q λ`.
For a section class `σ = a μ + b λ`, that is `a q - b p = 1`, the Seifert pair of the core is
`(q, -b)` (`TauCeti.SolidTorus.seifertPair_meridian_eq`): the multiplicity of the core is `q`, and
`β p ≡ 1 (mod q)`. Conversely every pair `(q, β)` with `β p ≡ 1 (mod q)` occurs for some section
class (`TauCeti.SolidTorus.exists_seifertPair_meridian_eq_iff`).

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
* `TauCeti.SolidTorus.boundaryHomeomorph`: the parametrization `S¹ × S¹ ≃ₜ ∂V` of the boundary
  torus of the solid torus.
* `TauCeti.SolidTorus.framedBoundaryTorus`: the boundary torus `∂V`, framed by `(μ, λ)`.

## Main results

* `Orientation.seifertPair_eq_iff`: for `s · h = 1`, the Seifert pair of `m` is `(α, β)` exactly
  when `m = α s + β h`.
* `Orientation.seifertPair_add_smul`: the change of section class.
* `TauCeti.SolidTorus.setOf_fiberSetoid_boundaryInclusion_one`: the fibre of `V(p, q)` through
  `(1, 1) ∈ ∂V` is the image of the `(p, q)` curve.
* `TauCeti.SolidTorus.intersectionForm_meridian_torusCurveClass`: `μ · h = q`.
* `TauCeti.SolidTorus.seifertPair_meridian_eq`: the Seifert pair of the core of `V(p, q)` relative
  to a section class `σ` is `(q, -b)`, with `b` the `λ`-coordinate of `σ`.
* `TauCeti.SolidTorus.exists_seifertPair_meridian_eq_iff`: the Seifert pairs of the core of
  `V(p, q)` are exactly the pairs `(q, β)` with `β p ≡ 1 (mod q)`.
* `TauCeti.SolidTorus.comap_twist_fiberSetoid`, `TauCeti.SolidTorus.comap_conjDisc_fiberSetoid`,
  `TauCeti.SolidTorus.exists_comap_fiberSetoid_eq_of_modEq`: fibre-preserving homeomorphisms
  between the models.
* `TauCeti.SolidTorus.singularHomologyMap_twist_torusCurveClass`,
  `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_twist`,
  `TauCeti.SolidTorus.seifertPair_singularHomologyMap_twist`: the twist on `H₁(∂V; ℤ)`.
* `TauCeti.SolidTorus.singularHomologyMap_conjDisc_torusCurveClass`,
  `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_conjDisc`,
  `TauCeti.SolidTorus.seifertPair_singularHomologyMap_conjDisc_neg`: the reflection on
  `H₁(∂V; ℤ)`.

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

/-! ### The boundary torus of the solid torus -/

/-- The parametrization `S¹ × S¹ ≃ₜ ∂V` of the boundary torus `∂V = ∂D² × S¹` of the solid torus
`V = D² × S¹` by `TauCeti.SolidTorus.boundaryInclusion`. -/
def boundaryHomeomorph : Circle × Circle ≃ₜ range boundaryInclusion :=
  isEmbedding_boundaryInclusion.toHomeomorph

/-- The parametrization of the boundary torus is `TauCeti.SolidTorus.boundaryInclusion`. -/
@[simp]
theorem coe_boundaryHomeomorph_apply (x : Circle × Circle) :
    (boundaryHomeomorph x : SolidTorus) = boundaryInclusion x :=
  (rfl)

/-- The **boundary torus of the solid torus** `V = D² × S¹`, framed by the parametrization
`TauCeti.SolidTorus.boundaryHomeomorph`: its meridian `μ` is the class of `∂D² × {1}`, the boundary
of the meridian disc `D² × {1}`, and its longitude `λ` is the class of `{1} × S¹`. -/
abbrev framedBoundaryTorus : FramedBoundaryTorus :=
  .ofHomeomorph boundaryHomeomorph

/-- The `(p, q)` curve is `s ↦ (uᵖ, u^q)` for `u = exp (2πis)`. -/
private theorem torusCurve_eq_zpow (p q : ℤ) (s : unitInterval) :
    torusCurve p q s = (unitToCircle s ^ p, unitToCircle s ^ q) := by
  rw [torusCurve_apply, unitToCircle_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
    mul_left_comm, mul_left_comm (q : ℝ)]

/-- **The fibres of `V(p, q)` on the boundary torus.** The fibre of `V(p, q)` through the point
`(1, 1)` of the boundary torus is the image of the `(p, q)` curve
`t ↦ (exp (2πipt), exp (2πiqt))`, which runs once along it in the direction of the circle action.
So its class in `H₁(∂V; ℤ)` is `torusCurveClass boundaryHomeomorph p q`, of coordinates `(p, q)`
(`TauCeti.FramedBoundaryTorus.coord_torusCurveClass`): the fibre class is `h = p μ + q λ`. -/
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

/-- **The meridian meets the fibre `q` times.** On the boundary torus of `V(p, q)`, oriented by its
framing (`μ · λ = 1`), the meridian `μ` and the fibre class `h = p μ + q λ` have intersection
number `μ · h = q`: the multiplicity of the core is `q`. -/
theorem intersectionForm_meridian_torusCurveClass (p q : ℤ) :
    framedBoundaryTorus.basis.orientation.intersectionForm (framedBoundaryTorus.basis 0)
      (torusCurveClass boundaryHomeomorph p q) = q := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- A class `σ = a μ + b λ` on the boundary torus is a section class of the fibre class
`h = p μ + q λ` of `V(p, q)`, that is `σ · h = 1`, exactly when `a q - b p = 1`. -/
theorem intersectionForm_torusCurveClass_eq_one_iff (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm σ
        (torusCurveClass boundaryHomeomorph p q) = 1 ↔
      (framedBoundaryTorus.coord σ).1 * q - (framedBoundaryTorus.coord σ).2 * p = 1 := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- **The Seifert pair of the core of `V(p, q)`.** For a section class `σ = a μ + b λ` of the fibre
class `h = p μ + q λ` (`a q - b p = 1`), the meridian is `μ = q σ - b h`: the Seifert pair of the
core relative to `σ` is `(q, -b)`. -/
theorem seifertPair_meridian_eq (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
        (torusCurveClass boundaryHomeomorph p q) = (q, -(framedBoundaryTorus.coord σ).2) := by
  simp [Orientation.seifertPair, FramedBoundaryTorus.intersectionForm_eq_coord]

/-- **The Seifert pairs of the core of `V(p, q)`.** The pairs `(α, β)` that occur as Seifert pairs
of the core of `V(p, q)` relative to a section class `σ` of the fibre class `h = p μ + q λ` are
exactly those with `α = q` and `β p ≡ 1 (mod q)`. In particular the local invariant `β mod q` is
determined by `p`, and for `q = 1` every integer `β` occurs. -/
theorem exists_seifertPair_meridian_eq_iff (p q α β : ℤ) :
    (∃ σ : framedBoundaryTorus.H,
        framedBoundaryTorus.basis.orientation.intersectionForm σ
            (torusCurveClass boundaryHomeomorph p q) = 1 ∧
          framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
            (torusCurveClass boundaryHomeomorph p q) = (α, β)) ↔
      α = q ∧ β * p ≡ 1 [ZMOD q] := by
  simp only [intersectionForm_torusCurveClass_eq_one_iff, seifertPair_meridian_eq,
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

/-- Every class on the boundary torus is the class of the torus curve of its coordinates. -/
private theorem eq_torusCurveClass_coord (x : framedBoundaryTorus.H) :
    x = torusCurveClass boundaryHomeomorph (framedBoundaryTorus.coord x).1
      (framedBoundaryTorus.coord x).2 :=
  framedBoundaryTorus.coord.injective (by simp)

/-- A self-map of the boundary torus that carries the `(a, b)` curve along the `(c, d)` curve sends
the class of the first to the class of the second. -/
private theorem singularHomologyMap_torusCurveClass_of_apply
    (ψ : C(range boundaryInclusion, range boundaryInclusion)) {a b c d : ℤ}
    (hψ : ∀ t, (ψ (boundaryHomeomorph (torusCurve a b t)) : SolidTorus) =
      boundaryInclusion (torusCurve c d t)) :
    ContinuousMap.singularHomologyMap ℤ 1 ψ (torusCurveClass boundaryHomeomorph a b) =
      torusCurveClass boundaryHomeomorph c d := by
  rw [torusCurveClass_eq_singularHomologyMap, torusCurveClass_eq_singularHomologyMap,
    ← ContinuousMap.singularHomologyMap_comp]
  exact ContinuousMap.singularHomologyMap_torusClass_eq_of_apply_torusCurve _ _
    fun t ↦ Subtype.ext (hψ t)

/-- The twist `(z, w) ↦ (z wᵏ, w)` preserves the boundary torus. -/
theorem preimage_twist_range_boundaryInclusion (k : ℤ) :
    twist k ⁻¹' range boundaryInclusion = range boundaryInclusion := by
  ext x
  simp [range_boundaryInclusion]

/-- **The twist on the boundary torus.** The restriction of the twist `(z, w) ↦ (z wᵏ, w)` to the
boundary torus sends the class of the `(a, b)` curve to the class of the `(a + k b, b)` curve. So
it fixes the meridian `μ`, sends the longitude `λ` to `k μ + λ`, and sends the fibre class
`p μ + q λ` of `V(p, q)` to the fibre class of `V(p + k q, q)`. -/
theorem singularHomologyMap_twist_torusCurveClass (k a b : ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1
        ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap
        (torusCurveClass boundaryHomeomorph a b) =
      torusCurveClass boundaryHomeomorph (a + k * b) b := by
  refine singularHomologyMap_torusCurveClass_of_apply _ fun t ↦ ?_
  rw [torusCurve_eq_zpow, torusCurve_eq_zpow, zpow_add, mul_comm k b, zpow_mul]
  simp

/-- **The twist preserves intersection numbers** on the boundary torus: it acts on `H₁(∂V; ℤ)` by
a matrix of determinant `1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_twist (k : ℤ) (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap y) =
      framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  rw [eq_torusCurveClass_coord x, eq_torusCurveClass_coord y,
    singularHomologyMap_twist_torusCurveClass, singularHomologyMap_twist_torusCurveClass]
  simp only [FramedBoundaryTorus.intersectionForm_eq_coord, coord_torusCurveClass]
  ring

/-- **The twist preserves Seifert pairs.** The image under the twist `(z, w) ↦ (z wᵏ, w)` of a
section class `σ` of the fibre class of `V(p, q)` is a section class of the fibre class of
`V(p + k q, q)` (`TauCeti.SolidTorus.intersectionForm_singularHomologyMap_twist`), relative to
which the core has the same Seifert pair. -/
theorem seifertPair_singularHomologyMap_twist (k p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0)
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap σ)
        (torusCurveClass boundaryHomeomorph (p + k * q) q) =
      framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
        (torusCurveClass boundaryHomeomorph p q) := by
  rw [seifertPair_meridian_eq]
  refine (seifertPair_meridian_eq _ _ _).trans ?_
  conv_lhs => rw [eq_torusCurveClass_coord σ, singularHomologyMap_twist_torusCurveClass]
  simp

/-- The reflection `(z, w) ↦ (conj z, w)` preserves the boundary torus. -/
theorem preimage_conjDisc_range_boundaryInclusion :
    conjDisc ⁻¹' range boundaryInclusion = range boundaryInclusion := by
  ext x
  simp [range_boundaryInclusion]

/-- **The reflection on the boundary torus.** The restriction of the reflection
`(z, w) ↦ (conj z, w)` to the boundary torus sends the class of the `(a, b)` curve to the class of
the `(-a, b)` curve. So it reverses the meridian `μ`, fixes the longitude `λ`, and sends the fibre
class `p μ + q λ` of `V(p, q)` to the fibre class of `V(-p, q)`. -/
theorem singularHomologyMap_conjDisc_torusCurveClass (a b : ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1
        (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap
        (torusCurveClass boundaryHomeomorph a b) =
      torusCurveClass boundaryHomeomorph (-a) b := by
  refine singularHomologyMap_torusCurveClass_of_apply _ fun t ↦ ?_
  rw [torusCurve_eq_zpow, torusCurve_eq_zpow, zpow_neg]
  refine Prod.ext (Subtype.ext ?_) (by simp)
  simp [-Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- **The reflection reverses intersection numbers** on the boundary torus: it acts on
`H₁(∂V; ℤ)` by a matrix of determinant `-1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_conjDisc (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap y) =
      -framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  rw [eq_torusCurveClass_coord x, eq_torusCurveClass_coord y,
    singularHomologyMap_conjDisc_torusCurveClass, singularHomologyMap_conjDisc_torusCurveClass]
  simp only [FramedBoundaryTorus.intersectionForm_eq_coord, coord_torusCurveClass]
  ring

/-- **The reflection negates the local invariant.** If `σ` is a section class of the fibre class
of `V(p, q)`, the image of `-σ` under the reflection `(z, w) ↦ (conj z, w)` is a section class of
the fibre class of `V(-p, q)` (`TauCeti.SolidTorus.intersectionForm_singularHomologyMap_conjDisc`),
relative to which the Seifert pair `(α, β)` of the core becomes `(α, -β)`. -/
theorem seifertPair_singularHomologyMap_conjDisc_neg (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0)
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap (-σ))
        (torusCurveClass boundaryHomeomorph (-p) q) =
      ((framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
          (torusCurveClass boundaryHomeomorph p q)).1,
        -(framedBoundaryTorus.basis.orientation.seifertPair (framedBoundaryTorus.basis 0) σ
          (torusCurveClass boundaryHomeomorph p q)).2) := by
  rw [seifertPair_meridian_eq]
  refine (seifertPair_meridian_eq _ _ _).trans ?_
  conv_lhs => rw [eq_torusCurveClass_coord (-σ), singularHomologyMap_conjDisc_torusCurveClass]
  simp

end SolidTorus

end TauCeti
