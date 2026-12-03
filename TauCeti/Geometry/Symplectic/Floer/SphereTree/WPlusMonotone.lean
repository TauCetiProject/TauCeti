/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.SphereTree
public import TauCeti.Geometry.Symplectic.Floer.WPlusMonotone

/-!
# Sphere-tree strata on w⁺-monotone targets

The sphere-tree dimension counts of `TauCeti.Geometry.Symplectic.Floer.SphereTree` exclude
sphere bubbles from the rigid and one-dimensional Floer problems as soon as every simple sphere
in the limit has nonnegative first Chern number. On a positively monotone or a spherically
`c₁`-zero target this holds for every nonconstant pseudoholomorphic sphere. On a w⁺-monotone
target (`TauCeti.Floer.IsWPlusMonotone`), the range of Lee's Floer–Novikov torsion for a
symplectomorphism, it holds only for the simple spheres that can occur for generic data. This file
proves that, and computes the incidence of a simple sphere with an orbit.

**Chern numbers of simple spheres.** Let the target have real dimension `2n`. The simple
pseudoholomorphic spheres of Chern number `c`, unmarked and unparametrized, form for a fixed
almost complex structure a family of expected dimension `2(n - 3) + 2c`
(`TauCeti.unmarkedVirtualDimension n 0 c`), and over a family of almost complex structures with
`q` parameters one of expected dimension `2(n - 3) + 2c + q`. For time-dependent data
`J_t`, `t ∈ S¹`, over a face of dimension `p` of a parameter space, a sphere bubble lives in the
fibre over its time `t` and its parameter, so `q = 1 + p`. For generic data the simple spheres in a
family of negative expected dimension do not exist, and the spheres that do exist have positive
area. On a w⁺-monotone target, a class of nonnegative area whose simple spheres form a family of
nonnegative expected dimension with `q ≤ 3` parameters has nonnegative Chern number
(`TauCeti.Floer.IsWPlusMonotone.chern_nonneg_of_unmarkedVirtualDimension_add_nonneg`):
nonnegative expected dimension gives `c ≥ 2 - n`, and the condition says that classes of
nonnegative area and Chern number at least `2 - n` have nonnegative Chern number. This covers the
time-dependent data over faces of dimension `p ≤ 2`, in particular the count windows `p ≤ 1`. The
bound `q ≤ 3` is sharp: with four parameters a family of expected dimension `0` can have negative
Chern number on a w⁺-monotone target
(`TauCeti.Floer.not_forall_chern_nonneg_of_unmarkedVirtualDimension_add_four_nonneg`).

**Bubbling costs two dimensions.** With these Chern numbers, the reduced strata with sphere trees
lose two dimensions for each simple sphere
(`TauCeti.Floer.IsWPlusMonotone.sphereTreeDimension_le_sub_two_mul_card`). For a single simple
sphere attached at one point the loss is exactly two (`TauCeti.Floer.sphereTreeDimension_eq`): a
core of index `r - 2c` with the sphere attached has expected dimension `r - 2`. This holds for any
problem whose index changes by `2 c₁(B)` with the class: translation-invariant cylinders of index
`r` over a face of dimension `p`, whose reduced stratum then has dimension `r - 3 + p`, two below
the main reduced dimension `r - 1 + p`; continuation cylinders, which have no translation
quotient; and periodic formal flows with variable period, of unreduced dimension `ψ(A) + 1 + p`,
taken modulo their translation circle, whose index `ψ` changes by `2 c₁(B)` when a sphere of
class `B` bubbles off in a fibre. So in the count windows the strata of nonnegative expected
dimension carry no sphere bubble
(`TauCeti.Floer.IsWPlusMonotone.brokenSphereTreeDimension_add_nonneg_iff`):
* for translation-invariant cylinders, the windows `(r, p) = (1, 0), (2, 0), (0, 1), (1, 1)` of the
  differential, its broken boundary, the slides and their boundary, where `r - 3 + p` is
  `-2, -1, -2, -1`;
* for continuation cylinders, the windows `(r, p) = (0, 0), (1, 0), (-1, 1), (0, 1)` of the
  continuation map, its boundary, the chain homotopy and its boundary.

**Sphere–orbit incidence.** The simple spheres of Chern number `c` with one marked point, in the
fibre over a time `t` and over a face of dimension `p`, form a family of expected dimension
`2n + 2c - 3 + p`. The incidence of the marked point with the graph of an orbit has codimension
`2n`, so it has expected dimension `2c - 3 + p`
(`TauCeti.Floer.sphereOrbitIncidenceDimension`, `TauCeti.Floer.sphereOrbitIncidenceDimension_eq`).
This is the reduced stratum of a stationary cylinder over the orbit with one simple sphere attached
(`TauCeti.Floer.sphereTreeDimension_add_sub_one_eq_sphereOrbitIncidenceDimension`). For Chern
number at most one and `p ≤ 1` it is nonpositive
(`TauCeti.Floer.sphereOrbitIncidenceDimension_nonpos`), and it vanishes only for `c = 1` and
`p = 1` (`TauCeti.Floer.sphereOrbitIncidenceDimension_eq_zero_iff`): for fixed data the spheres of
Chern number `0` or `1` meet no end orbit, while in a one-parameter family the spheres of Chern
number one can meet an end orbit at isolated parameters.

These are statements about expected dimensions. That the simple spheres of a family of negative
expected dimension do not exist for generic data, and that strata of negative expected dimension
are empty, is the transversality of simple spheres and of their evaluation maps, which is not proved
here.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, arXiv:math/0111313, the w⁺-monotonicity assumption
  and the sphere-bubbling dimension counts for symplectomorphisms.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on sphere bubbling in weakly monotone Floer theory.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Definition 6.4.1 (semipositivity) and Theorem 6.6.1.
-/

public section

open Finset

namespace TauCeti.Floer

section ChernNumber

variable {S : Type*} [AddGroup S] {ω : S →+ ℝ} {c : S →+ ℤ} {n : ℕ}

/-- **Simple spheres in families of at most three parameters have nonnegative Chern number on
w⁺-monotone targets.** On w⁺-monotone data of a target of real dimension `2n`, a class of
nonnegative area whose unmarked simple spheres form, over a family of `q ≤ 3` parameters, a family
of nonnegative expected dimension `2(n - 3) + 2 c₁ + q` has nonnegative first Chern number. -/
theorem IsWPlusMonotone.chern_nonneg_of_unmarkedVirtualDimension_add_nonneg
    (h : IsWPlusMonotone ω c n) {s : S} (hω : 0 ≤ ω s) {q : ℤ} (hq : q ≤ 3)
    (hdim : 0 ≤ unmarkedVirtualDimension n 0 (c s) + q) : 0 ≤ c s := by
  rw [unmarkedVirtualDimension_def] at hdim
  push_cast at hdim
  exact h.chern_nonneg hω (by omega)

/-- **The bound on the number of parameters is sharp.** For `n ≥ 2` the conclusion of
`TauCeti.Floer.IsWPlusMonotone.chern_nonneg_of_unmarkedVirtualDimension_add_nonneg` fails for
families of four parameters: on `ℤ` with area `s ↦ s` and first Chern number `s ↦ (1 - n) s`, which
are w⁺-monotone because no Chern number lies in `(0, n - 2]`, the class `1` has positive area and
negative Chern number `1 - n`, and its spheres form a family of expected dimension `0` over four
parameters. -/
theorem not_forall_chern_nonneg_of_unmarkedVirtualDimension_add_four_nonneg (hn : 2 ≤ n) :
    ¬ ∀ (ω : ℤ →+ ℝ) (c : ℤ →+ ℤ), IsWPlusMonotone ω c n → ∀ s, 0 < ω s →
      0 ≤ unmarkedVirtualDimension n 0 (c s) + 4 → 0 ≤ c s := by
  intro h
  have hw : IsWPlusMonotone (Int.castAddHom ℝ) ((1 - n : ℤ) • AddMonoidHom.id ℤ) n := by
    rw [isWPlusMonotone_iff]
    intro s hs hsn
    simp only [AddMonoidHom.coe_smul, AddMonoidHom.coe_id, Pi.smul_apply, id_eq,
      smul_eq_mul] at hs hsn
    rcases le_or_gt 0 s with h0 | h0 <;> nlinarith
  have := h _ _ hw 1 (by simp) (by simp [unmarkedVirtualDimension_def]; omega)
  simp only [AddMonoidHom.coe_smul, AddMonoidHom.coe_id, Pi.smul_apply, id_eq, smul_eq_mul,
    mul_one] at this
  omega

end ChernNumber

section Incidence

/-- The expected dimension of the incidence of a simple pseudoholomorphic sphere of Chern number `c`
with the graph of an orbit, in a target of real dimension `2n`, over a face of dimension `p` of the
parameter space. The simple spheres with one marked point, in the fibre over a time `t` and a
parameter, form a family of expected dimension `2(n - 3) + 2c + 2 + 1 + p`, and the incidence of
the marked point with the graph of the orbit has codimension `2n`. -/
def sphereOrbitIncidenceDimension (n c p : ℤ) : ℤ :=
  unmarkedVirtualDimension n 0 c + 2 + 1 + p - 2 * n

theorem sphereOrbitIncidenceDimension_def (n c p : ℤ) :
    sphereOrbitIncidenceDimension n c p = unmarkedVirtualDimension n 0 c + 2 + 1 + p - 2 * n := by
  rw [sphereOrbitIncidenceDimension]

/-- The incidence of a simple sphere of Chern number `c` with an orbit has expected dimension
`2c - 3 + p`, independent of the dimension of the target. -/
theorem sphereOrbitIncidenceDimension_eq (n c p : ℤ) :
    sphereOrbitIncidenceDimension n c p = 2 * c - 3 + p := by
  rw [sphereOrbitIncidenceDimension, unmarkedVirtualDimension_def]
  push_cast
  ring

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq P]

/-- **The sphere–orbit incidence as a stratum of a stationary cylinder.** A single simple sphere of
Chern number `c` attached at one point of the stationary cylinder `(s, t) ↦ x(t)` over an orbit `x`,
whose core has expected dimension `0`, gives over a face of dimension `p`, modulo the translation
of the cylinder, a stratum of the expected dimension of the incidence of the sphere with `x`. -/
theorem sphereTreeDimension_add_sub_one_eq_sphereOrbitIncidenceDimension [Unique κ] (n c p : ℤ)
    {parent : κ → Option κ} (hparent : ∀ w, parent w = none) (node root : κ → P) :
    sphereTreeDimension n 0 (fun _ => c) parent node root + p - 1 =
      sphereOrbitIncidenceDimension n c p := by
  rw [sphereTreeDimension_eq (fun v w _ _ => Subsingleton.elim v w)
    (fun v w hw => by simp [hparent] at hw), sphereOrbitIncidenceDimension_eq]
  simp only [sum_const, card_univ, Fintype.card_unique, one_smul, Nat.cast_one]
  ring

/-- For Chern number at most one and over a face of dimension at most one, the incidence of a
simple sphere with an orbit has nonpositive expected dimension. -/
theorem sphereOrbitIncidenceDimension_nonpos (n : ℤ) {c p : ℤ} (hc : c ≤ 1) (hp : p ≤ 1) :
    sphereOrbitIncidenceDimension n c p ≤ 0 := by
  rw [sphereOrbitIncidenceDimension_eq]
  omega

/-- **Sphere–orbit incidences in the count windows.** For Chern number at most one and over a face
of dimension at most one, the incidence of a simple sphere with an orbit has expected dimension
zero exactly for Chern number one in a one-parameter family; for fixed data it is negative. -/
theorem sphereOrbitIncidenceDimension_eq_zero_iff (n : ℤ) {c p : ℤ} (hc : c ≤ 1) (hp : p ≤ 1) :
    sphereOrbitIncidenceDimension n c p = 0 ↔ c = 1 ∧ p = 1 := by
  rw [sphereOrbitIncidenceDimension_eq]
  omega

end Incidence

section Reduction

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ} {n : ℕ}
  {κ P : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq P] {ι : Type*} [Fintype ι]

/-- **The dimension count for sphere bubbles on w⁺-monotone targets.** Let `ind A` be the expected
dimension of a Floer problem in class `A`, changing by `2 c₁(B)` when the class changes by `B`, and
let a limit consist of a core of class `A₀` and nonconstant bubbles `v` of classes
`B v = m v • B' (ρ v)`, covering the simple spheres `κ`. On w⁺-monotone data, if every simple sphere
has nonnegative area and forms, over a family of `q ≤ 3` parameters, a family of nonnegative
expected dimension, the reduced stratum has expected dimension at most
`ind (A₀ + ∑ v, B v) - 2 #κ`. -/
theorem IsWPlusMonotone.sphereTreeDimension_le_sub_two_mul_card (h : IsWPlusMonotone ω c n)
    {q : ℤ} (hq : q ≤ 3) {ind : S → ℤ} (hind : ∀ A B, ind (A + B) = ind A + 2 * c B) (A₀ : S)
    {B : ι → S} {B' : κ → S} {m : ι → ℕ} {ρ : ι → κ} (hB : ∀ v, B v = m v • B' (ρ v))
    (hm : ∀ v, 0 < m v) (hρ : Function.Surjective ρ) (harea : ∀ w, 0 ≤ ω (B' w))
    (hdim : ∀ w, 0 ≤ unmarkedVirtualDimension n 0 (c (B' w)) + q) (parent : κ → Option κ)
    (node root : κ → P) :
    sphereTreeDimension n (ind A₀) (fun w => c (B' w)) parent node root ≤
      ind (A₀ + ∑ v, B v) - 2 * Fintype.card κ :=
  TauCeti.Floer.sphereTreeDimension_le_sub_two_mul_card c hind A₀ hB hm hρ
    (fun w => h.chern_nonneg_of_unmarkedVirtualDimension_add_nonneg (harea w) hq (hdim w))
    parent node root

end Reduction

section Broken

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ} {n : ℕ}
  {L : Type*} [Fintype L] {κ : L → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
  {P : L → Type*} [∀ ℓ, DecidableEq (P ℓ)] {ι : L → Type*} [∀ ℓ, Fintype (ι ℓ)]

/-- **The strata of the count windows on w⁺-monotone targets.** Consider the limits of a family of
Floer problems over a face of dimension `p` of the parameter space: broken configurations with
levels `ℓ`, those in `T` taken modulo translation (or modulo the translation circle of a periodic
formal flow), each carrying a tree of simple spheres. On w⁺-monotone data, if every simple sphere
has nonnegative area and forms, over a family of `q ≤ 3` parameters, a family of nonnegative
expected dimension, and the stratum without bubbles has expected dimension
`∑ ℓ, ind ℓ (A₀ ℓ + ∑ v, B ℓ v) + p - #T` at most one, then the stratum has nonnegative expected
dimension exactly when it carries no nonconstant sphere bubble and at most
`∑ ℓ, ind ℓ (A₀ ℓ + ∑ v, B ℓ v) + p` of its levels are taken modulo translation. -/
theorem IsWPlusMonotone.brokenSphereTreeDimension_add_nonneg_iff (h : IsWPlusMonotone ω c n)
    (p : ℤ) {q : ℤ} (hq : q ≤ 3) {ind : L → S → ℤ}
    (hind : ∀ ℓ A B, ind ℓ (A + B) = ind ℓ A + 2 * c B) (A₀ : L → S) {B : ∀ ℓ, ι ℓ → S}
    {B' : ∀ ℓ, κ ℓ → S} {m : ∀ ℓ, ι ℓ → ℕ} {ρ : ∀ ℓ, ι ℓ → κ ℓ}
    (hB : ∀ ℓ v, B ℓ v = m ℓ v • B' ℓ (ρ ℓ v)) (hm : ∀ ℓ v, 0 < m ℓ v)
    (hρ : ∀ ℓ, Function.Surjective (ρ ℓ)) (harea : ∀ ℓ w, 0 ≤ ω (B' ℓ w))
    (hdim : ∀ ℓ w, 0 ≤ unmarkedVirtualDimension n 0 (c (B' ℓ w)) + q) (T : Finset L)
    (hA : ∑ ℓ, ind ℓ (A₀ ℓ + ∑ v, B ℓ v) + p - #T ≤ 1)
    (parent : ∀ ℓ, κ ℓ → Option (κ ℓ)) (node root : ∀ ℓ, κ ℓ → P ℓ) :
    0 ≤ brokenSphereTreeDimension n (fun ℓ => ind ℓ (A₀ ℓ)) (fun ℓ w => c (B' ℓ w)) parent node
        root T + p ↔
      (∀ ℓ, IsEmpty (κ ℓ)) ∧ (#T : ℤ) ≤ ∑ ℓ, ind ℓ (A₀ ℓ + ∑ v, B ℓ v) + p :=
  TauCeti.Floer.brokenSphereTreeDimension_add_nonneg_iff p c hind A₀ hB hm hρ
    (fun ℓ w => h.chern_nonneg_of_unmarkedVirtualDimension_add_nonneg (harea ℓ w) hq (hdim ℓ w))
    T hA parent node root

end Broken

end TauCeti.Floer
