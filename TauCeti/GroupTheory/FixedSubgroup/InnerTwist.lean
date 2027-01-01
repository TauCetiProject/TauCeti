/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.FixedSubgroup.TwistedTransporter
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# The fixed points of an inner twist of an endomorphism

Let `F` be an endomorphism of a group `G` and `x : G`. The *inner twist* of `F` by `x` is the
endomorphism `g ↦ x * F g * x⁻¹`, written `(MulAut.conj x : G →* G).comp F`. Its fixed subgroup is
the stabilizer of `x` under `F`-twisted conjugation `g • x = g * x * (F g)⁻¹`, and its cosets are
the fibres of the orbit map `g ↦ g⁻¹ * x * F g`. It is also the case of one
endomorphism and one element of the twisted centralizer `TauCeti.twistedCentralizer`.

Changing `x` by twisted conjugation transports the fixed subgroup by ordinary conjugation
(`MonoidHom.fixedSubgroupConjEquiv`). This commutes with intertwining homomorphisms
(`MonoidHom.map_fixedSubgroupConjEquiv`).

Suppose `x` is fixed by `F ^ m` and write `y = x * F x * ⋯ * F^(m - 1) x` for its twisted norm.
The `m`-th power of the inner twist is the inner twist of `F ^ m` by `y`, and `F ^ m` fixes `y`;
so if `y ^ r = 1`, the inner twist and `F` have the same `m * r`-th power, and every fixed point
of the inner twist is fixed by `F ^ (m * r)`. When the positive powers of `F` have finitely many
fixed points, `y` lies in the finite group of fixed points of `F ^ m`, so such an `r ≠ 0` exists
and the inner twist has finitely many fixed points.

This is the finiteness of twisted stabilizers in the proof of Lang's theorem: for the Frobenius
endomorphism `F` of the group of points of an algebraic group over an algebraic closure of a
finite field, every point is fixed by a positive power of `F`, each of which has finitely many
fixed points, so the orbit map `g ↦ g⁻¹ * x * F g` of every point `x` has finite fibres. The same
holds for an endomorphism one of whose positive powers is such a Frobenius.

Suppose instead that `F ^ m` is the identity. Then the `m`-th power of the inner twist is
conjugation by `y`, so the fixed points of the inner twist centralize `y`. When `F` is a cyclic
shift of `m` copies of a group `Q`, they are isomorphic to the centralizer of the image of `y` in
`Q`: see `MonoidHom.fixedSubgroupConjCompEquivCentralizer` in
`TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro`.

## Main results

* `MonoidHom.fixedSubgroupConjEquiv` transports the fixed subgroup by conjugation with `g`
  when `b` changes to `g * b * (F g)⁻¹`.
* `MonoidHom.fixedSubgroup_conj_one_comp` and `MonoidHom.fixedSubgroup_conj_comp_id` are the
  cases of the representative `1` and of the identity endomorphism.
* `MonoidHom.map_fixedSubgroupConjEquiv` shows that this transport commutes with intertwining
  homomorphisms.
* `MonoidHom.conj_comp_comp_conj_comp_of_comp_eq`: an intertwining homomorphism `ψ` followed by
  conjugation with `y` intertwines the inner twists by `t` and by `b`, for
  `ψ t = y⁻¹ * b * F' y`.
* `MonoidHom.twistedStabilizerMap`: the resulting homomorphism between the stabilizers under twisted
  conjugation.
* `MonoidHom.mem_fixedSubgroup_conj_comp_iff`: `g` is fixed by the inner twist of `F` by `x`
  when `x * F g * x⁻¹ = g`; equivalently, by
  `MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul`, when `x * F g = g * x`.
* `MonoidHom.conj_mem_fixedSubgroup_conj_comp_iff`: for `g` fixed by `F`, the conjugate
  `y * g * y⁻¹` is fixed by the inner twist of `F` by `b` exactly when `y⁻¹ * b * F y` commutes
  with `g`.
* `MonoidHom.stabilizer_twistedConjAction`: the stabilizer of `x` under `F`-twisted conjugation
  is the fixed subgroup of the inner twist of `F` by `x`. The resulting isomorphism is
  `MonoidHom.stabilizerTwistedConjActionEquiv`.
* `MonoidHom.map_stabilizer_twistedConjAction`: if all `g` with `g⁻¹ * κ b * τ g = κ b` come from
  the source of an injective intertwining homomorphism `κ`, the stabilizer of `κ b` is the image of
  the stabilizer of `b`.
* `MonoidHom.twistedCentralizer_const_eq_fixedSubgroup`: this fixed subgroup is the twisted
  centralizer `TauCeti.twistedCentralizer` of the constant families `F` and `x`.
* `MonoidHom.twistedConjugate_eq_self_iff` and
  `MonoidHom.twistedConjugate_eq_twistedConjugate_iff`: the orbit map of `x` takes the value `x`
  at `g` exactly when the inner twist of `F` by `x` fixes `g`, and the same value at `g` and `h`
  exactly when it fixes `g * h⁻¹`.
* `MonoidHom.finite_preimage_twistedConjugate`: the orbit map of `x` has finite fibres when the
  inner twist of `F` by `x` has finitely many fixed points.
* `Monoid.End.fixedSubgroup_conj_comp_le_fixedSubgroup_pow`: the fixed points of the inner twist
  by `x` are fixed by `F ^ (m * r)`, when `F ^ m` fixes `x` and the twisted norm of `x` of length
  `m` has `r`-th power `1`.
* `Monoid.End.finite_fixedSubgroup_conj_comp`: the inner twist by `x` has finitely many fixed
  points, when a positive power of `F` fixes `x` and every positive power of `F` has finitely
  many fixed points.
* `MonoidHom.iterate_conj_comp_apply_eq_self_iff`: when `F ^ m` is the identity, the `m`-th power
  of the inner twist by `x` fixes exactly the centralizer of the twisted norm of `x` of length `m`.
* `MonoidHom.fixedSubgroup_conj_comp_le_centralizer`: in that case, the fixed points of the inner
  twist by `x` centralize this norm.

## References

* J. S. Milne, *Algebraic Groups*, Theorem 17.96.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Memoirs AMS 80 (1968).
-/

public section

open TauCeti

variable {G : Type*} [Group G]

namespace MonoidHom

/-- An element `g` is fixed by the inner twist of `F` by `x` when `x * F g * x⁻¹ = g`. -/
theorem mem_fixedSubgroup_conj_comp_iff (F : G →* G) (x g : G) :
    g ∈ fixedSubgroup ((MulAut.conj x : G →* G).comp F) ↔ x * F g * x⁻¹ = g := by
  rw [mem_fixedSubgroup, comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply]

/-- **The twisted equation.** An element `g` is fixed by the inner twist `g ↦ x * F g * x⁻¹` when
`x * F g = g * x`. -/
theorem mem_fixedSubgroup_conj_comp_iff_mul_eq_mul (F : G →* G) (x g : G) :
    g ∈ fixedSubgroup ((MulAut.conj x : G →* G).comp F) ↔ x * F g = g * x := by
  rw [mem_fixedSubgroup_conj_comp_iff, mul_inv_eq_iff_eq_mul]

/-- The stabilizer of `x` under `F`-twisted conjugation `g • x = g * x * (F g)⁻¹` is the fixed
subgroup of the inner twist `g ↦ x * F g * x⁻¹` of `F` by `x`. -/
theorem stabilizer_twistedConjAction (F : G →* G) (x : G) :
    @MulAction.stabilizer G G _ F.twistedConjAction x =
      fixedSubgroup ((MulAut.conj x : G →* G).comp F) := by
  ext g
  rw [mem_stabilizer_twistedConjAction_iff, mem_fixedSubgroup_conj_comp_iff_mul_eq_mul,
    mul_inv_eq_iff_eq_mul, eq_comm]

/-- The stabilizer of `x` under `F`-twisted conjugation is isomorphic to the fixed subgroup of the
inner twist `g ↦ x * F g * x⁻¹` of `F` by `x`. The isomorphism does not change the element of
`G`. -/
def stabilizerTwistedConjActionEquiv (F : G →* G) (x : G) :
    @MulAction.stabilizer G G _ F.twistedConjAction x ≃*
      fixedSubgroup ((MulAut.conj x : G →* G).comp F) :=
  MulEquiv.subgroupCongr (stabilizer_twistedConjAction F x)

/-- The isomorphism `stabilizerTwistedConjActionEquiv` keeps the element of `G`. -/
@[simp]
theorem coe_stabilizerTwistedConjActionEquiv_apply (F : G →* G) (x : G)
    (g : @MulAction.stabilizer G G _ F.twistedConjAction x) :
    (F.stabilizerTwistedConjActionEquiv x g : G) = g :=
  MulEquiv.subgroupCongr_apply _ _

/-- The inverse of `stabilizerTwistedConjActionEquiv` keeps the element of `G`. -/
@[simp]
theorem coe_stabilizerTwistedConjActionEquiv_symm_apply (F : G →* G) (x : G)
    (g : fixedSubgroup ((MulAut.conj x : G →* G).comp F)) :
    ((F.stabilizerTwistedConjActionEquiv x).symm g : G) = g :=
  MulEquiv.subgroupCongr_symm_apply _ _

/-- The twisted centralizer `TauCeti.twistedCentralizer` of the constant families `F` and `x` is the
fixed subgroup of the inner twist `g ↦ x * F g * x⁻¹` of `F` by `x`. So the results on twisted
transporters apply to this fixed subgroup. -/
theorem twistedCentralizer_const_eq_fixedSubgroup (ι : Type*) [Nonempty ι] (F : G →* G) (x : G) :
    TauCeti.twistedCentralizer (fun _ : ι ↦ F) (fun _ ↦ x) =
      fixedSubgroup ((MulAut.conj x : G →* G).comp F) := by
  rw [twistedCentralizer_eq_iInf_stabilizer, iInf_const, stabilizer_twistedConjAction]

/-- The orbit map `g ↦ g⁻¹ * x * F g` of `x` for `F`-twisted conjugation takes the value `x` at
`g` exactly when `g` is fixed by the inner twist `k ↦ x * F k * x⁻¹` of `F` by `x`. -/
theorem twistedConjugate_eq_self_iff (F : G →* G) (x g : G) :
    F.twistedConjugate x g = x ↔ g ∈ fixedSubgroup ((MulAut.conj x : G →* G).comp F) := by
  rw [mem_fixedSubgroup_conj_comp_iff_mul_eq_mul, twistedConjugate_apply, mul_assoc,
    inv_mul_eq_iff_eq_mul]

/-- Two elements `g` and `h` have the same image under the orbit map `g ↦ g⁻¹ * x * F g` of `x`
for `F`-twisted conjugation exactly when `g * h⁻¹` is fixed by the inner twist
`k ↦ x * F k * x⁻¹` of `F` by `x`. -/
theorem twistedConjugate_eq_twistedConjugate_iff (F : G →* G) (x g h : G) :
    F.twistedConjugate x g = F.twistedConjugate x h ↔
      g * h⁻¹ ∈ fixedSubgroup ((MulAut.conj x : G →* G).comp F) := by
  rw [← twistedConjugate_eq_self_iff, twistedConjugate_mul, inv_inv, map_inv,
    mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, twistedConjugate_apply F x h, mul_assoc]

/-- For `g` fixed by `F`, the conjugate `y * g * y⁻¹` is fixed by the inner twist of `F` by `b`
exactly when `y⁻¹ * b * F y` commutes with `g`. -/
theorem conj_mem_fixedSubgroup_conj_comp_iff {F : G →* G} {g : G} (hg : F g = g) (b y : G) :
    y * g * y⁻¹ ∈ fixedSubgroup ((MulAut.conj b : G →* G).comp F) ↔
      y⁻¹ * b * F y ∈ Subgroup.centralizer {g} := by
  rw [← twistedConjugate_eq_twistedConjugate_iff, twistedConjugate_mul, hg, mul_assoc,
    inv_mul_eq_iff_eq_mul, twistedConjugate_apply, Subgroup.mem_centralizer_singleton_iff,
    commute_iff_eq]

/-- If the inner twist `g ↦ x * F g * x⁻¹` of `F` by `x` has finitely many fixed points, the
orbit map `g ↦ g⁻¹ * x * F g` of `x` for `F`-twisted conjugation has finite fibres: each nonempty
fibre is a coset of the fixed subgroup of the inner twist. -/
theorem finite_preimage_twistedConjugate (F : G →* G) (x z : G)
    [Finite (fixedSubgroup ((MulAut.conj x : G →* G).comp F))] :
    (F.twistedConjugate x ⁻¹' {z}).Finite := by
  rcases (F.twistedConjugate x ⁻¹' {z}).eq_empty_or_nonempty with h | ⟨h, hh⟩
  · rw [h]
    exact Set.finite_empty
  · refine ((Set.toFinite
      (fixedSubgroup ((MulAut.conj x : G →* G).comp F) : Set G)).image (· * h)).subset
      fun g hg ↦ ⟨g * h⁻¹, ?_, inv_mul_cancel_right g h⟩
    exact (F.twistedConjugate_eq_twistedConjugate_iff x g h).mp (hg.trans hh.symm)

/-- An intertwining map also intertwines the inner twists at corresponding points. -/
theorem comp_conj_comp_of_comp_eq {G' : Type*} [Group G'] {F : G →* G} {F' : G' →* G'}
    (ψ : G →* G') (hψ : ψ.comp F = F'.comp ψ) (b : G) :
    ψ.comp ((MulAut.conj b : G →* G).comp F) =
      ((MulAut.conj (ψ b) : G' →* G').comp F').comp ψ := by
  ext x
  have hx : ψ (F x) = F' (ψ x) := DFunLike.congr_fun hψ x
  simp only [comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_inv, hx]

/-- **Descent of twisted centralizers.** Let `κ : G →* G'` be an injective homomorphism intertwining
`σ` with `τ`, and suppose that every `g` whose `τ`-twisted conjugate of `κ b` is `κ b` lies in the
image of `κ`. Then the `τ`-centralizer of `κ b` is the image of the `σ`-centralizer of `b`. -/
theorem map_stabilizer_twistedConjAction {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ) (hinj : Function.Injective κ) {b : G}
    (h : ∀ g, τ.twistedConjugate (κ b) g = κ b → g ∈ κ.range) :
    (@MulAction.stabilizer _ _ _ σ.twistedConjAction b).map κ =
      @MulAction.stabilizer _ _ _ τ.twistedConjAction (κ b) := by
  rw [stabilizer_twistedConjAction, stabilizer_twistedConjAction]
  exact κ.map_fixedSubgroup_eq_of_injective (comp_conj_comp_of_comp_eq κ hκ b) hinj
    fun g hg ↦ h g ((twistedConjugate_eq_self_iff τ (κ b) g).2 hg)

/-- Conjugation by `g` intertwines the inner twist of `F` by `b` with the inner twist of `F`
by `g * b * (F g)⁻¹`. -/
theorem conj_comp_conj_comp (F : G →* G) (b g : G) :
    (MulAut.conj g : G →* G).comp ((MulAut.conj b : G →* G).comp F) =
      ((MulAut.conj (g * b * (F g)⁻¹) : G →* G).comp F).comp
        (MulAut.conj g : G →* G) := by
  ext x
  simp only [comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply]
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Let `ψ` intertwine `F` with `F'`, and let `ψ t = y⁻¹ * b * F' y`. The homomorphism
`x ↦ y * ψ x * y⁻¹` intertwines the inner twist of `F` by `t` with the inner twist of `F'` by
`b`. -/
theorem conj_comp_comp_conj_comp_of_comp_eq {G' : Type*} [Group G'] {F : G →* G} {F' : G' →* G'}
    (ψ : G →* G') (hψ : ψ.comp F = F'.comp ψ) {t : G} {b y : G'} (ht : ψ t = y⁻¹ * b * F' y) :
    ((MulAut.conj y : G' →* G').comp ψ).comp ((MulAut.conj t : G →* G).comp F) =
      ((MulAut.conj b : G' →* G').comp F').comp ((MulAut.conj y : G' →* G').comp ψ) := by
  have hb : y * ψ t * (F' y)⁻¹ = b := by rw [ht]; group
  rw [comp_assoc, comp_conj_comp_of_comp_eq ψ hψ t, ← comp_assoc, conj_comp_conj_comp, hb,
    comp_assoc]

/-- A homomorphism `ψ` intertwining `F` with `F'` carries the stabilizer of `t` under `F`-twisted
conjugation to the stabilizer of `b = y * ψ t * (F' y)⁻¹` under `F'`-twisted conjugation, by
`g ↦ y * ψ g * y⁻¹`. -/
def twistedStabilizerMap {G' : Type*} [Group G'] {F : G →* G} {F' : G' →* G'} {ψ : G →* G'}
    (hψ : ψ.comp F = F'.comp ψ) {t : G} {b y : G'} (ht : y * ψ t * (F' y)⁻¹ = b) :
    @MulAction.stabilizer G G _ F.twistedConjAction t →*
      @MulAction.stabilizer G' G' _ F'.twistedConjAction b :=
  have ht' : ψ t = y⁻¹ * b * F' y := by simp [← ht, mul_assoc]
  ((F'.stabilizerTwistedConjActionEquiv b).symm.toMonoidHom.comp
    (fixedSubgroupMap _ (conj_comp_comp_conj_comp_of_comp_eq ψ hψ ht'))).comp
      (F.stabilizerTwistedConjActionEquiv t).toMonoidHom

/-- The map of twisted stabilizers sends `g` to `y * ψ g * y⁻¹`. -/
@[simp]
theorem coe_twistedStabilizerMap {G' : Type*} [Group G'] {F : G →* G} {F' : G' →* G'}
    {ψ : G →* G'} (hψ : ψ.comp F = F'.comp ψ) {t : G} {b y : G'} (ht : y * ψ t * (F' y)⁻¹ = b)
    (g : @MulAction.stabilizer G G _ F.twistedConjAction t) :
    (twistedStabilizerMap hψ ht g : G') = y * ψ g * y⁻¹ := by
  simp [twistedStabilizerMap]

/-- Changing the representative `b` to `g * b * (F g)⁻¹` transports the fixed subgroup
of the inner twist by conjugation with `g`. -/
def fixedSubgroupConjEquiv (F : G →* G) (b g : G) :
    ↥(fixedSubgroup ((MulAut.conj b : G →* G).comp F)) ≃*
      ↥(fixedSubgroup ((MulAut.conj (g * b * (F g)⁻¹) : G →* G).comp F)) :=
  fixedSubgroupCongr (MulAut.conj g) (F.conj_comp_conj_comp b g)

/-- The change of representative uses `g` on both sides of the fixed element. -/
@[simp]
theorem coe_fixedSubgroupConjEquiv_apply (F : G →* G) (b g : G)
    (x : fixedSubgroup ((MulAut.conj b : G →* G).comp F)) :
    (F.fixedSubgroupConjEquiv b g x : G) = g * (x : G) * g⁻¹ := by
  rw [fixedSubgroupConjEquiv, coe_fixedSubgroupCongr_apply, MulAut.conj_apply]

/-- The inverse change of representative conjugates by `g⁻¹`. -/
@[simp]
theorem coe_fixedSubgroupConjEquiv_symm_apply (F : G →* G) (b g : G)
    (x : fixedSubgroup ((MulAut.conj (g * b * (F g)⁻¹) : G →* G).comp F)) :
    ((F.fixedSubgroupConjEquiv b g).symm x : G) = g⁻¹ * (x : G) * g := by
  rw [fixedSubgroupConjEquiv, coe_fixedSubgroupCongr_symm_apply, MulAut.conj_symm_apply]

/-- The inner twist of `F` by `1` has the fixed subgroup of `F`. -/
theorem fixedSubgroup_conj_one_comp (F : G →* G) :
    fixedSubgroup ((MulAut.conj (1 : G) : G →* G).comp F) = fixedSubgroup F := by
  rw [map_one]
  -- The automorphism `1 : MulAut G` is the identity map by definition.
  rfl

/-- The fixed subgroup of the inner automorphism by `x` is the centralizer of `x`. -/
theorem fixedSubgroup_conj_comp_id (x : G) :
    fixedSubgroup ((MulAut.conj x : G →* G).comp (MonoidHom.id G)) =
      Subgroup.centralizer {x} := by
  ext g
  rw [mem_fixedSubgroup_conj_comp_iff_mul_eq_mul, MonoidHom.id_apply,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]

/-- Two successive changes of representative, by `g` and then by `g'`, agree with the change
by `g' * g`. -/
theorem coe_fixedSubgroupConjEquiv_mul_apply (F : G →* G) (b g g' : G)
    (x : fixedSubgroup ((MulAut.conj b : G →* G).comp F)) :
    (F.fixedSubgroupConjEquiv b (g' * g) x : G) =
      F.fixedSubgroupConjEquiv (g * b * (F g)⁻¹) g' (F.fixedSubgroupConjEquiv b g x) := by
  simp only [coe_fixedSubgroupConjEquiv_apply, mul_inv_rev, mul_assoc]

/-- **Naturality of representative change.** A homomorphism `ψ` intertwining `F` and `F'`
commutes with transport on fixed subgroups, in the ambient target group. -/
theorem map_fixedSubgroupConjEquiv {G' : Type*} [Group G'] {F : G →* G} {F' : G' →* G'}
    (ψ : G →* G') (hψ : ψ.comp F = F'.comp ψ) (b g : G)
    (x : fixedSubgroup ((MulAut.conj b : G →* G).comp F)) :
    ψ (F.fixedSubgroupConjEquiv b g x) =
      (F'.fixedSubgroupConjEquiv (ψ b) (ψ g)
        (ψ.fixedSubgroupMap (comp_conj_comp_of_comp_eq ψ hψ b) x) : G') := by
  simp only [coe_fixedSubgroupConjEquiv_apply, coe_fixedSubgroupMap_apply, map_mul, map_inv]

section Periodic

variable (F : G →* G)

/-- **The power of an inner twist of a periodic endomorphism.** If `F^[m] = id`, the points fixed by
the `m`-th iterate of the inner twist `g ↦ x * F g * x⁻¹` are the elements of the centralizer of the
twisted norm `x * F x * ⋯ * F^(m - 1) x`. In particular the inner twist has period `m` on that
centralizer. -/
theorem iterate_conj_comp_apply_eq_self_iff {m : ℕ} (hF : ∀ y, (⇑F)^[m] y = y) (x g : G) :
    (⇑((MulAut.conj x : G →* G).comp F))^[m] g = g ↔
      g ∈ Subgroup.centralizer {F.twistedNorm m x} := by
  rw [Subgroup.mem_centralizer_singleton_iff, iterate_conj_comp_apply, hF, mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- If `F^[m] = id`, the fixed points of the inner twist `g ↦ x * F g * x⁻¹` centralize the twisted
norm `x * F x * ⋯ * F^(m - 1) x`. -/
theorem fixedSubgroup_conj_comp_le_centralizer {m : ℕ} (hF : ∀ y, (⇑F)^[m] y = y) (x : G) :
    fixedSubgroup ((MulAut.conj x : G →* G).comp F) ≤
      Subgroup.centralizer {F.twistedNorm m x} := fun g hg ↦
  (F.iterate_conj_comp_apply_eq_self_iff hF x g).mp
    (Function.iterate_fixed (mem_fixedSubgroup.mp hg) m)

/-- The iterates of `F` on a fixed point `g` of the inner twist `g ↦ x * F g * x⁻¹` are the
conjugates of `g` by the inverses of the twisted norms of `x`. -/
theorem iterate_apply_of_mem_fixedSubgroup_conj_comp {x g : G}
    (hg : g ∈ fixedSubgroup ((MulAut.conj x : G →* G).comp F)) (i : ℕ) :
    (⇑F)^[i] g = (F.twistedNorm i x)⁻¹ * g * F.twistedNorm i x := by
  have h := iterate_conj_comp_apply F x i g
  rw [Function.iterate_fixed (mem_fixedSubgroup.mp hg) i, eq_mul_inv_iff_mul_eq] at h
  rw [mul_assoc, h, inv_mul_cancel_left]

end Periodic

end MonoidHom

namespace Monoid.End

variable (F : Monoid.End G)

/-- If `F ^ m` fixes `x` and the twisted norm `y = x * F x * ⋯ * F^(m - 1) x` satisfies
`y ^ r = 1`, every fixed point of the inner twist `g ↦ x * F g * x⁻¹` of `F` by `x` is fixed by
`F ^ (m * r)`: the two endomorphisms have the same `m * r`-th power. -/
theorem fixedSubgroup_conj_comp_le_fixedSubgroup_pow {x : G} {m r : ℕ} (hx : (F ^ m) x = x)
    (hr : MonoidHom.twistedNorm F m x ^ r = 1) :
    fixedSubgroup ((MulAut.conj x : G →* G).comp F) ≤
      fixedSubgroup ((F ^ (m * r) : Monoid.End G) : G →* G) := fun g hg ↦ by
  rw [Monoid.End.coe_pow] at hx
  exact mem_fixedSubgroup.mpr <| (congrFun ((Monoid.End.coe_pow _ F (m * r)).trans
    (MonoidHom.iterate_conj_comp_eq_iterate F hx hr).symm) g).trans
    (Function.iterate_fixed (mem_fixedSubgroup.mp hg) _)

/-- **An inner twist by a periodic element has finitely many fixed points, when every positive
power of the endomorphism does.** If every positive power of `F` has finitely many fixed points
and `x` is fixed by a positive power of `F`, the inner twist `g ↦ x * F g * x⁻¹` of `F` by `x`
has finitely many fixed points. -/
theorem finite_fixedSubgroup_conj_comp
    (hF : ∀ n ≠ 0, Finite (fixedSubgroup ((F ^ n : Monoid.End G) : G →* G))) {x : G} {m : ℕ}
    (hm : m ≠ 0) (hx : (F ^ m) x = x) :
    Finite (fixedSubgroup ((MulAut.conj x : G →* G).comp F)) := by
  have := hF m hm
  -- The twisted norm of `x` lies in the finite group of fixed points of `F ^ m`.
  have hy : MonoidHom.twistedNorm F m x ∈ fixedSubgroup ((F ^ m : Monoid.End G) : G →* G) := by
    have hx' : (⇑F)^[m] x = x := by rwa [Monoid.End.coe_pow] at hx
    exact mem_fixedSubgroup.mpr <| (congrFun (Monoid.End.coe_pow _ F m) _).trans <|
      (MonoidHom.iterate_twistedNorm F m m x).trans (congrArg _ hx')
  have hr : MonoidHom.twistedNorm F m x ^ Nat.card (fixedSubgroup (F ^ m)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ hy)
  have := hF _ (mul_ne_zero hm (Nat.card_pos (α := fixedSubgroup (F ^ m))).ne')
  exact Finite.of_injective _
    (Subgroup.inclusion_injective (F.fixedSubgroup_conj_comp_le_fixedSubgroup_pow hx hr))

end Monoid.End
