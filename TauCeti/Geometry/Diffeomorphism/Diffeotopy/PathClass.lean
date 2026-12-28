/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Group
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homotopy
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic

/-!
# Path classes of diffeotopies through a subgroup

Let `S` be a subgroup of the group of self-diffeomorphisms of a manifold `M`, for instance the
symplectomorphisms of a symplectic form, and consider the diffeotopies `φ_t` all of whose time
slices lie in `S` (`TauCeti.Diffeotopy.sliceSubgroup S`). Two such diffeotopies `φ_t` and `ψ_t` are
**homotopic through `S`** (`TauCeti.Diffeotopy.HomotopicWith S`) when they are joined by a homotopy
fixing both time ends (`TauCeti.Diffeotopy.Homotopic`) all of whose intermediate maps lie in `S`:
a smooth map `G : (M × [0, 1]) × [0, 1] → M` with a smooth inverse in the space variable, joining
the motion `(x, t) ↦ φ_t x` at `s = 0` to that of `ψ_t` at `s = 1`, with `G ((x, 0), s) = x` and
`G ((x, 1), s) = φ₁ x`, and such that every map `x ↦ G ((x, t), s)` is an element of `S`. For the
symplectomorphism group these are the homotopies of symplectic isotopies through symplectic
isotopies.

Homotopy through `S` is an equivalence relation on the diffeotopies through `S`
(`TauCeti.Diffeotopy.HomotopicWith.refl`, `TauCeti.Diffeotopy.HomotopicWith.symm`,
`TauCeti.Diffeotopy.HomotopicWith.trans`), compatible with the pointwise product
`(φ ψ)_t = φ_t ∘ ψ_t` (`TauCeti.Diffeotopy.HomotopicWith.mul_congr`), and it identifies a
diffeotopy through `S` with its reparametrizations fixing both time ends
(`TauCeti.Diffeotopy.reparam_homotopicWith`). So it is a congruence on the
group `sliceSubgroup S` (`TauCeti.Diffeotopy.homotopicWithCon`), and its quotient is the group of
**path classes through `S`** (`TauCeti.Diffeotopy.PathClass S`): the paths from the identity in
`S`, modulo homotopy in `S` fixing both ends, with the pointwise product. Homotopic diffeotopies end
at the same diffeomorphism, so the final diffeomorphism descends to a homomorphism
(`TauCeti.Diffeotopy.PathClass.final`), whose image is the group of final diffeomorphisms of
diffeotopies through `S` (`TauCeti.Diffeotopy.PathClass.range_final`) and whose kernel consists of
the classes of loops. Correcting a diffeotopy `φ_t` by a diffeotopy `ψ_t` contractible through
`S` does not change its class: `φ_t` is homotopic through `S` to `ψ_t⁻¹ ∘ φ_t`
(`TauCeti.Diffeotopy.HomotopicWith.homotopicWith_trans_symm`). For the subgroup
`Diffeomorph.fixingSubgroup s` of diffeomorphisms fixing every point of `s`, the diffeotopies
through it are those whose maps all fix `s`
(`TauCeti.Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff`).

Homotopy through `S` also respects the temporal operations of
`TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam`, which keep a diffeotopy through `S` inside
`sliceSubgroup S` (`TauCeti.Diffeotopy.reparam_mem_sliceSubgroup`,
`TauCeti.Diffeotopy.reverse_mem_sliceSubgroup`, `TauCeti.Diffeotopy.concat_mem_sliceSubgroup`).
The concatenation of `φ` and then `ψ` is homotopic through `S` to the pointwise composite
`ψ_t ∘ φ_t` (`TauCeti.Diffeotopy.concat_homotopicWith_trans`), and the time reversal
`φ_{1 - t} ∘ φ₁⁻¹` to the pointwise inverse `φ_t⁻¹`
(`TauCeti.Diffeotopy.reverse_homotopicWith_symm`); both operations respect homotopy through `S`.
So on path classes the concatenation of `φ` and then `ψ` has class `[ψ] * [φ]`
(`TauCeti.Diffeotopy.PathClass.mk_concat`), time reversal is the inverse
(`TauCeti.Diffeotopy.PathClass.mk_reverse`), and a reparametrization fixing both ends does not
change the class (`TauCeti.Diffeotopy.PathClass.mk_reparam`).

The diffeotopies are those of `TauCeti.Diffeotopy`; they are not required to be constant near the
ends of the time interval. Every path class has a collared representative, stationary near both
time ends (`TauCeti.Diffeotopy.PathClass.exists_isCollared_mk_eq`), and the group of collared
diffeotopies through `S` modulo collared homotopy through `S` is isomorphic to the group of path
classes (`TauCeti.Diffeotopy.CollaredPathClass.toPathClassEquiv`, in
`TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass.Collared`).

## Main definitions

* `TauCeti.Diffeotopy.HomotopicWith S`: homotopy of diffeotopies fixing both time ends through
  maps in `S`.
* `TauCeti.Diffeotopy.homotopicWithCon S`: homotopy through `S` as a congruence on the group of
  diffeotopies through `S`.
* `TauCeti.Diffeotopy.PathClass S`: the group of path classes through `S`.
* `TauCeti.Diffeotopy.PathClass.mk`, `TauCeti.Diffeotopy.PathClass.final`: the class of a
  diffeotopy, and the final diffeomorphism of a class.

## Main results

* `TauCeti.Diffeotopy.concat_homotopicWith_trans`, `TauCeti.Diffeotopy.reverse_homotopicWith_symm`:
  the path-class laws of concatenation and time reversal through `S`.
* `TauCeti.Diffeotopy.PathClass.mk_concat`, `TauCeti.Diffeotopy.PathClass.mk_reverse`: concatenation
  is the product of path classes and time reversal is the inverse.
* `TauCeti.Diffeotopy.PathClass.exists_isCollared_mk_eq`: every path class has a collared
  representative.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (homotopy classes of symplectic isotopies with fixed end
  points, and the universal cover of the identity component of the symplectomorphism group).
-/

public section

noncomputable section

namespace TauCeti

namespace Diffeotopy

open unitInterval
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} {Φ Φ' Ψ Ψ' Θ : Diffeotopy J n M}

variable (S) in
/-- Two diffeotopies are **homotopic through** a subgroup `S` of self-diffeomorphisms when they
are joined by a homotopy fixing both time ends all of whose intermediate maps lie in `S`. That is,
a `C^n` map `G : (M × [0, 1]) × [0, 1] → M` joins the motion `(x, t) ↦ φ_t x` of `Φ` at `s = 0` to
the motion of `Ψ` at `s = 1`, fixes both time ends, `G ((x, 0), s) = x` and `G ((x, 1), s) = φ₁ x`,
has a `C^n` inverse `G'` in the space variable (`TauCeti.Diffeotopy.IsHomotopy`), and every map
`x ↦ G ((x, t), s)` is an element of `S`. Forgetting the last condition gives
`TauCeti.Diffeotopy.Homotopic`. -/
def HomotopicWith (Φ Ψ : Diffeotopy J n M) : Prop :=
  ∃ G G' : (M × I) × I → M, IsHomotopy Φ Ψ G G' ∧ ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G ((x, t), s)

/-- Unfold homotopy through `S`: a homotopy of diffeotopies fixing both time ends, with a `C^n`
inverse in the space variable, all of whose intermediate maps lie in `S`. -/
theorem homotopicWith_iff : HomotopicWith S Φ Ψ ↔
    ∃ G G' : (M × I) × I → M, IsHomotopy Φ Ψ G G' ∧ ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G ((x, t), s) :=
  Iff.rfl

/-- Diffeotopies homotopic through `S` are homotopic. -/
theorem HomotopicWith.homotopic (h : HomotopicWith S Φ Ψ) : Φ.Homotopic Ψ := by
  obtain ⟨G, G', h, -⟩ := h
  exact h.homotopic

/-- Diffeotopies homotopic through `S` have the same final diffeomorphism. -/
theorem HomotopicWith.final_eq (h : HomotopicWith S Φ Ψ) : Φ.final = Ψ.final :=
  h.homotopic.final_eq

/-- A homotopy through a smaller subgroup is a homotopy through a larger one. -/
theorem HomotopicWith.mono {S' : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} (hS : S ≤ S')
    (h : HomotopicWith S Φ Ψ) : HomotopicWith S' Φ Ψ := by
  obtain ⟨G, G', h, hS'⟩ := h
  refine ⟨G, G', h, fun t s ↦ ?_⟩
  obtain ⟨f, hf, hfG⟩ := hS' t s
  exact ⟨f, hS hf, hfG⟩

/-- A diffeotopy through `S` is homotopic through `S` to itself, through the constant
homotopy. -/
theorem HomotopicWith.refl (hΦ : Φ ∈ sliceSubgroup S) : HomotopicWith S Φ Φ :=
  ⟨_, _, IsHomotopy.refl Φ, fun t _ ↦ ⟨Φ.timeSlice t, mem_sliceSubgroup.1 hΦ t, funext fun x ↦ by
    dsimp only
    rw [cylinderMap_apply, timeSlice_apply]⟩⟩

/-- Homotopy through `S` is symmetric: run the homotopy backwards. -/
theorem HomotopicWith.symm (h : HomotopicWith S Φ Ψ) : HomotopicWith S Ψ Φ := by
  obtain ⟨G, K, h, hS⟩ := h
  exact ⟨_, _, h.symm, fun t s ↦ hS t (σ s)⟩

/-- **Homotopy through `S` is transitive**, at finite regularity and at `C^∞`: glue the two
homotopies, each reparametrized to be stationary near the joining time. -/
theorem HomotopicWith.trans (h : HomotopicWith S Φ Ψ) (h' : HomotopicWith S Ψ Θ) (hn : n ≤ ∞) :
    HomotopicWith S Φ Θ := by
  obtain ⟨G, K, h, hS⟩ := h
  obtain ⟨G', K', h', hS'⟩ := h'
  refine ⟨_, _, h.trans h' hn, fun t s ↦ ?_⟩
  -- At a fixed homotopy time the glued map is a slice of one of the two homotopies.
  dsimp only
  split_ifs
  exacts [hS t _, hS' t _]

/-- If the intermediate maps `x ↦ G ((x, t), s)` and `x ↦ G' ((x, t), s)` of two homotopies lie
in `S`, so do the intermediate maps `x ↦ G' ((G ((x, t), s), t), s)` of their composite, the
homotopy of `TauCeti.Diffeotopy.IsHomotopy.trans_congr`. -/
theorem exists_mem_coe_eq_comp {G G' : (M × I) × I → M}
    (hS : ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G ((x, t), s))
    (hS' : ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G' ((x, t), s)) (t s : I) :
    ∃ f ∈ S, ⇑f = fun x ↦ G' ((G ((x, t), s), t), s) := by
  obtain ⟨f, hf, hfG⟩ := hS t s
  obtain ⟨f', hf', hf'G⟩ := hS' t s
  refine ⟨f' * f, S.mul_mem hf' hf, funext fun x ↦ ?_⟩
  rw [Diffeomorph.mul_apply, hf'G, hfG]

/-- **Homotopy through `S` is compatible with the pointwise product.** If `Φ` is homotopic through
`S` to `Φ'` and `Ψ` to `Ψ'`, then `φ_t ∘ ψ_t` is homotopic through `S` to `φ'_t ∘ ψ'_t`. -/
theorem HomotopicWith.mul_congr (h : HomotopicWith S Φ Φ') (h' : HomotopicWith S Ψ Ψ') :
    HomotopicWith S (Φ * Ψ) (Φ' * Ψ') := by
  obtain ⟨G, K, h', hS⟩ := h'
  obtain ⟨G', K', h, hS'⟩ := h
  rw [mul_def, mul_def]
  exact ⟨_, _, h'.trans_congr h, exists_mem_coe_eq_comp hS hS'⟩

/-- **A reparametrization through `S` is homotopic through `S` to the original diffeotopy.** If
every time slice of `Φ` lies in `S` and `ρ` fixes both ends of the unit interval, then
`Φ.reparam ρ` is homotopic to `Φ` relative to both time ends through time slices of `Φ`. -/
theorem reparam_homotopicWith (hΦ : Φ ∈ sliceSubgroup S) {ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯}
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) : HomotopicWith S (Φ.reparam ρ) Φ :=
  ⟨_, _, Φ.isHomotopy_reparam h₀ h₁, fun t s ↦
    ⟨Φ.timeSlice (Set.Icc.convexComb (ρ t) t s), mem_sliceSubgroup.1 hΦ _,
      funext fun _ ↦ timeSlice_apply _ _ _⟩⟩

/-- The left end of a homotopy through `S` is a diffeotopy through `S`: its time slices are the
intermediate maps of the homotopy at homotopy time `0`. -/
theorem HomotopicWith.mem_sliceSubgroup_left (h : HomotopicWith S Φ Ψ) : Φ ∈ sliceSubgroup S := by
  obtain ⟨G, G', hG, hS⟩ := h
  obtain ⟨-, hG₀, -⟩ := isHomotopy_iff.1 hG
  refine mem_sliceSubgroup.2 fun t ↦ ?_
  obtain ⟨f, hf, hfG⟩ := hS t 0
  convert hf
  refine _root_.Diffeomorph.ext fun x ↦ ?_
  simp only [timeSlice_apply, hfG, hG₀, cylinderMap_apply]

/-- The right end of a homotopy through `S` is a diffeotopy through `S`. -/
theorem HomotopicWith.mem_sliceSubgroup_right (h : HomotopicWith S Φ Ψ) : Ψ ∈ sliceSubgroup S :=
  h.symm.mem_sliceSubgroup_left

/-- A diffeotopy is homotopic through `S` to itself exactly when it is a diffeotopy through
`S`. -/
@[simp]
theorem homotopicWith_self_iff : HomotopicWith S Φ Φ ↔ Φ ∈ sliceSubgroup S :=
  ⟨HomotopicWith.mem_sliceSubgroup_left, HomotopicWith.refl⟩

/-- **Homotopy through `S` is compatible with the pointwise inverse.** If `Φ` is homotopic through
`S` to `Φ'`, then `φ_t⁻¹` is homotopic through `S` to `φ'_t⁻¹`. -/
theorem HomotopicWith.symm_congr (h : HomotopicWith S Φ Φ') : HomotopicWith S Φ.symm Φ'.symm := by
  -- `φ_t⁻¹ = (φ_t⁻¹ ∘ φ'_t) ∘ φ'_t⁻¹`, and `φ_t⁻¹ ∘ φ'_t` is homotopic to `φ_t⁻¹ ∘ φ_t = id`.
  have key := ((HomotopicWith.refl (inv_mem h.mem_sliceSubgroup_left)).mul_congr h.symm).mul_congr
    (HomotopicWith.refl (inv_mem h.mem_sliceSubgroup_right))
  rwa [mul_inv_cancel_right, inv_mul_cancel, one_mul, inv_def, inv_def] at key

/-- **Correcting by a contractible diffeotopy.** If `Ψ` is homotopic through `S` to the constant
diffeotopy and the corrected diffeotopy `ψ_t⁻¹ ∘ φ_t` runs through `S`, then `φ_t` is homotopic
through `S` to `ψ_t⁻¹ ∘ φ_t`, since `φ_t = ψ_t ∘ (ψ_t⁻¹ ∘ φ_t)`. -/
theorem HomotopicWith.homotopicWith_trans_symm (hΨ : HomotopicWith S Ψ (Diffeotopy.refl J n M))
    (hΦΨ : Φ.trans Ψ.symm ∈ sliceSubgroup S) : HomotopicWith S Φ (Φ.trans Ψ.symm) := by
  have key := hΨ.mul_congr (HomotopicWith.refl hΦΨ)
  rwa [← one_def, one_mul, mul_def, trans_assoc, symm_trans_self, trans_refl] at key

/-- A diffeotopy runs through the diffeomorphisms fixing every point of `s` exactly when each of its
maps `φ_t` is the identity on `s`. -/
theorem mem_sliceSubgroup_fixingSubgroup_iff {s : Set M} :
    Φ ∈ sliceSubgroup (_root_.Diffeomorph.fixingSubgroup s) ↔
      ∀ t, Set.EqOn (fun x ↦ Φ (t, x)) id s := by
  simp only [mem_sliceSubgroup, _root_.Diffeomorph.mem_fixingSubgroup_iff, timeSlice_apply,
    Set.EqOn, id]

/-! ### Reparametrization, reversal and concatenation through `S` -/

/-- A reparametrization of a diffeotopy through `S` is a diffeotopy through `S`: its time slices
`φ_{ρ t} ∘ φ_{ρ 0}⁻¹` are composites of elements of `S`. -/
theorem reparam_mem_sliceSubgroup (hΦ : Φ ∈ sliceSubgroup S) (ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯) :
    Φ.reparam ρ ∈ sliceSubgroup S := by
  refine mem_sliceSubgroup.2 fun t ↦ ?_
  rw [timeSlice_reparam, ← _root_.Diffeomorph.inv_def, ← _root_.Diffeomorph.mul_def]
  exact S.mul_mem (mem_sliceSubgroup.1 hΦ _) (S.inv_mem (mem_sliceSubgroup.1 hΦ _))

/-- The time reversal `φ_{1 - t} ∘ φ₁⁻¹` of a diffeotopy through `S` is a diffeotopy through
`S`. -/
theorem reverse_mem_sliceSubgroup (hΦ : Φ ∈ sliceSubgroup S) : Φ.reverse ∈ sliceSubgroup S := by
  rw [reverse_def]
  exact reparam_mem_sliceSubgroup hΦ _

/-- The initial part `s ↦ φ_{t s}` of a diffeotopy through `S` is a diffeotopy through `S`. -/
theorem initialPart_mem_sliceSubgroup (hΦ : Φ ∈ sliceSubgroup S) (t : I) :
    Φ.initialPart t ∈ sliceSubgroup S := by
  rw [initialPart_def]
  exact reparam_mem_sliceSubgroup hΦ _

/-- The concatenation of two diffeotopies through `S` is a diffeotopy through `S`. -/
theorem concat_mem_sliceSubgroup (hΦ : Φ ∈ sliceSubgroup S) (hΨ : Ψ ∈ sliceSubgroup S)
    (hn : n ≤ ∞) : Φ.concat Ψ hn ∈ sliceSubgroup S := by
  rw [concat_def, ← mul_def]
  exact mul_mem (reparam_mem_sliceSubgroup hΨ _) (reparam_mem_sliceSubgroup hΦ _)

/-- **The path-class law of concatenation through `S`.** The concatenation of two diffeotopies
through `S` is homotopic through `S` to their pointwise composite `ψ_t ∘ φ_t`. -/
theorem concat_homotopicWith_trans (hΦ : Φ ∈ sliceSubgroup S) (hΨ : Ψ ∈ sliceSubgroup S)
    (hn : n ≤ ∞) : HomotopicWith S (Φ.concat Ψ hn) (Φ.trans Ψ) := by
  -- Both are pointwise composites, of the two reparametrizations and of the two diffeotopies.
  simpa only [concat_def, mul_def] using
    (reparam_homotopicWith hΨ (collaredSecondHalf_zero hn) (collaredSecondHalf_one hn)).mul_congr
      (reparam_homotopicWith hΦ (collaredFirstHalf_zero hn) (collaredFirstHalf_one hn))

/-- **The path-class law of time reversal through `S`.** The reversal `φ_{1 - t} ∘ φ₁⁻¹` of a
diffeotopy through `S` is homotopic through `S` to its pointwise inverse `φ_t⁻¹`, through
composites `φ_a ∘ φ_b⁻¹` of its time slices. -/
theorem reverse_homotopicWith_symm (hΦ : Φ ∈ sliceSubgroup S) :
    HomotopicWith S Φ.reverse Φ.symm :=
  ⟨_, _, Φ.isHomotopy_reverse, fun t s ↦
    ⟨Φ.timeSlice (Set.Icc.convexComb (σ t) 0 s) * (Φ.timeSlice (Set.Icc.convexComb 1 t s))⁻¹,
      S.mul_mem (mem_sliceSubgroup.1 hΦ _) (S.inv_mem (mem_sliceSubgroup.1 hΦ _)),
      funext fun _ ↦ by rw [_root_.Diffeomorph.mul_apply, _root_.Diffeomorph.inv_apply,
        symm_timeSlice_apply, timeSlice_apply]⟩⟩

/-- **Concatenation is compatible with homotopy through `S`.** -/
theorem HomotopicWith.concat_congr (h : HomotopicWith S Φ Φ') (h' : HomotopicWith S Ψ Ψ')
    (hn : n ≤ ∞) : HomotopicWith S (Φ.concat Ψ hn) (Φ'.concat Ψ' hn) := by
  have htrans : HomotopicWith S (Φ.trans Ψ) (Φ'.trans Ψ') := by
    simpa only [mul_def] using h'.mul_congr h
  exact ((concat_homotopicWith_trans h.mem_sliceSubgroup_left h'.mem_sliceSubgroup_left hn).trans
    htrans hn).trans
    (concat_homotopicWith_trans h.mem_sliceSubgroup_right h'.mem_sliceSubgroup_right hn).symm hn

/-- **Time reversal is compatible with homotopy through `S`.** -/
theorem HomotopicWith.reverse_congr (h : HomotopicWith S Φ Φ') (hn : n ≤ ∞) :
    HomotopicWith S Φ.reverse Φ'.reverse :=
  ((reverse_homotopicWith_symm h.mem_sliceSubgroup_left).trans h.symm_congr hn).trans
    (reverse_homotopicWith_symm h.mem_sliceSubgroup_right).symm hn

variable (S) in
/-- **Homotopy through `S` as a congruence** on the group of diffeotopies through `S`, for
`n ≤ ∞`. -/
def homotopicWithCon (hn : n ≤ ∞) : Con (sliceSubgroup S) where
  r Φ Ψ := HomotopicWith S Φ Ψ
  iseqv := ⟨fun Φ ↦ HomotopicWith.refl Φ.property, HomotopicWith.symm,
    fun h h' ↦ h.trans h' hn⟩
  mul' h h' := HomotopicWith.mul_congr h h'

/-- Two diffeotopies through `S` are related by the congruence exactly when they are homotopic
through `S`. -/
@[simp]
theorem homotopicWithCon_apply (hn : n ≤ ∞) (Φ Ψ : sliceSubgroup S) :
    homotopicWithCon S hn Φ Ψ ↔ HomotopicWith S Φ Ψ :=
  Iff.rfl

variable (S) in
/-- The **group of path classes through `S`**: the diffeotopies all of whose time slices lie in
`S`, modulo homotopy through `S` fixing both time ends, with the pointwise product
`(φ ψ)_t = φ_t ∘ ψ_t`. For the stabilizer of a symplectic form these are the classes of
symplectic isotopies starting at the identity. -/
abbrev PathClass (hn : n ≤ ∞) : Type _ :=
  (homotopicWithCon S hn).Quotient

namespace PathClass

variable (hn : n ≤ ∞)

variable (S) in
/-- The path class of a diffeotopy through `S`, as a group homomorphism. -/
def mk : sliceSubgroup S →* PathClass S hn :=
  (homotopicWithCon S hn).mk'

variable {hn}

/-- The path class of a diffeotopy is its class for the congruence `homotopicWithCon S hn`. -/
theorem mk_def (Φ : sliceSubgroup S) : mk S hn Φ = (homotopicWithCon S hn).mk' Φ :=
  (rfl)

/-- Every path class is the class of a diffeotopy through `S`. -/
theorem mk_surjective : Function.Surjective (mk S hn) :=
  (homotopicWithCon S hn).mk'_surjective

/-- Two diffeotopies through `S` have the same path class exactly when they are homotopic through
`S`. -/
@[simp]
theorem mk_eq_mk_iff {Φ Ψ : sliceSubgroup S} : mk S hn Φ = mk S hn Ψ ↔ HomotopicWith S Φ Ψ :=
  (homotopicWithCon S hn).eq

variable (S hn) in
/-- The **final diffeomorphism of a path class**: homotopic diffeotopies have the same final
diffeomorphism. -/
def final : PathClass S hn →* M ≃ₘ^n⟮J, J⟯ M :=
  (homotopicWithCon S hn).lift ((finalHom J n M).comp (sliceSubgroup S).subtype)
    fun _ _ h ↦ (Con.ker_rel _).2 (by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, finalHom_apply]
      exact HomotopicWith.final_eq h)

/-- The final diffeomorphism of the class of a diffeotopy is its final diffeomorphism. -/
@[simp]
theorem final_mk (Φ : sliceSubgroup S) : final S hn (mk S hn Φ) = (Φ : Diffeotopy J n M).final := by
  rw [mk_def, final, Con.lift_mk']
  exact finalHom_apply _

/-- The final diffeomorphism of a path class lies in `S`. -/
theorem final_mem (γ : PathClass S hn) : final S hn γ ∈ S := by
  obtain ⟨Φ, rfl⟩ := mk_surjective γ
  rw [final_mk]
  exact final_mem_of_mem_sliceSubgroup Φ.property

/-- **The image of the final diffeomorphism** consists of the final diffeomorphisms of the
diffeotopies through `S`. -/
theorem range_final :
    (final S hn).range = (sliceSubgroup S).map (finalHom J n M) := by
  ext φ
  simp only [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨Φ, rfl⟩ := mk_surjective γ
    exact ⟨Φ, Φ.property, by rw [final_mk, finalHom_apply]⟩
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨mk S hn ⟨Φ, hΦ⟩, by rw [final_mk, finalHom_apply]⟩

/-- **The path class of a reparametrization** fixing both ends of the interval is the class of
the original diffeotopy. -/
@[simp]
theorem mk_reparam (Φ : sliceSubgroup S) {ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯} (h₀ : ρ 0 = 0)
    (h₁ : ρ 1 = 1) :
    mk S hn ⟨(Φ : Diffeotopy J n M).reparam ρ, reparam_mem_sliceSubgroup Φ.property ρ⟩ =
      mk S hn Φ :=
  mk_eq_mk_iff.2 (reparam_homotopicWith Φ.property h₀ h₁)

/-- **The path class of a concatenation** of `Φ` and then `Ψ` is the product of their classes,
`[Ψ] * [Φ]`, the class of the pointwise composite `ψ_t ∘ φ_t`. -/
@[simp]
theorem mk_concat (Φ Ψ : sliceSubgroup S) :
    mk S hn ⟨(Φ : Diffeotopy J n M).concat Ψ hn,
        concat_mem_sliceSubgroup Φ.property Ψ.property hn⟩ = mk S hn Ψ * mk S hn Φ := by
  rw [← map_mul, mk_eq_mk_iff, Subgroup.coe_mul, mul_def]
  exact concat_homotopicWith_trans Φ.property Ψ.property hn

/-- **The path class of a time reversal** is the inverse of the class. -/
@[simp]
theorem mk_reverse (Φ : sliceSubgroup S) :
    mk S hn ⟨(Φ : Diffeotopy J n M).reverse, reverse_mem_sliceSubgroup Φ.property⟩ =
      (mk S hn Φ)⁻¹ := by
  rw [← map_inv, mk_eq_mk_iff, Subgroup.coe_inv, inv_def]
  exact reverse_homotopicWith_symm Φ.property

/-- **Every path class has a collared representative**, a diffeotopy through `S` stationary near
both time ends: the concatenation of any representative with the constant diffeotopy. -/
theorem exists_isCollared_mk_eq (γ : PathClass S hn) :
    ∃ Φ : sliceSubgroup S, (Φ : Diffeotopy J n M).IsCollared ∧ mk S hn Φ = γ := by
  obtain ⟨Φ, rfl⟩ := mk_surjective γ
  refine ⟨⟨(Φ : Diffeotopy J n M).concat (1 : sliceSubgroup S) hn,
    concat_mem_sliceSubgroup Φ.property (1 : sliceSubgroup S).property hn⟩,
    isCollared_concat _ _ hn, ?_⟩
  rw [mk_concat, map_one, one_mul]

end PathClass

end Diffeotopy

end TauCeti
