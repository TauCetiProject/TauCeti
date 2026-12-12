/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Basic

/-!
# Restricting coinduction to a supplement

Let `H` and `K` be subgroups of a group `G` and `σ` a representation of `H`. Restricting a function
in the coinduction `σ.coind H.subtype` to `K` gives a function on `K` that is left covariant under
`H ∩ K`, that is, a function in the coinduction from `H ∩ K` to `K` of the restriction of `σ`. This
restriction map commutes with right translation by `K`.

If `G = H K`, the restriction map is bijective: a function `f` in the coinduction is determined by
its values on `K` through `f (h * k) = σ h (f k)`, and every `(H ∩ K)`-covariant function `φ` on `K`
extends to `G` by `h * k ↦ σ h (φ k)`, which is well defined because two decompositions
`h * k = h' * k'` differ by the element `h'⁻¹ * h = k' * k⁻¹` of `H ∩ K`. So the restriction of
`Ind_H^G σ` to `K` is `Ind_{H ∩ K}^K σ`. This is the case of a single double coset `H \ G / K` of
the Mackey restriction formula. For a parabolic subgroup `P` and a maximal compact subgroup `K` of
a reductive group with `G = P K` (the Iwasawa decomposition), it is the *compact picture* of a
representation induced from `P`: its vectors are the functions on `K` covariant under `P ∩ K`.

For a topological group `G` and an open subgroup `K`, a vector is smooth for `G` exactly when it is
smooth for `K`, so under `G = H K` restriction also identifies the smooth induction, the smooth
vectors of `σ.coind H.subtype`, with the smooth vectors of the coinduction from `H ∩ K` to `K`.

The representation of `H ∩ K` is any `τ` that acts through `σ`, rather than the composite of `σ`
with the inclusion, so that a character of `H` given by a different formula on `H ∩ K` can be used
directly.

## Main definitions

* `Representation.coindRes σ τ hτ`: restriction to `K` of the coinduction `σ.coind H.subtype`, a
  `K`-equivariant map to the coinduction of `τ` from `H ∩ K` to `K`.
* `Representation.coindResEquivOfMulEqUniv σ τ hτ hHK`: under `G = H K`, this restriction is an
  isomorphism of representations of `K`.

## Main results

* `Representation.coindRes_injective`: under `G = H K`, a coinduced function is determined by its
  restriction to `K`.
* `Representation.coindRes_surjective`: under `G = H K`, every `(H ∩ K)`-covariant function on `K`
  extends to a function in the coinduction.
* `Representation.coindResEquivOfMulEqUniv_symm_apply_mul`: the extension takes the value
  `σ h (φ k)` at `h * k`.
* `Representation.mem_smoothVectors_comp_subtype_iff`: for an open subgroup `K`, a vector is smooth
  for `G` exactly when it is smooth for `K`.
* `Representation.coindRes_mem_smoothVectors_iff`,
  `Representation.coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff`: for `K` open and
  `G = H K`, a coinduced function is smooth exactly when its restriction to `K` is, so restriction
  identifies smooth induction `Ind_H^G σ` with the smooth vectors of `Ind_{H ∩ K}^K σ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4 and §3.1.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W) (τ : Representation A ↥(H ⊓ K) W)

/-- The restriction to `K` of a function in the coinduction `σ.coind H.subtype` lies in the
coinduction to `K` of a representation `τ` of `H ∩ K` acting through `σ`. -/
theorem comp_subtype_mem_coindV (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (f : σ.coindV H.subtype) :
    f.val ∘ K.subtype ∈ τ.coindV (Subgroup.inclusion inf_le_right) := fun x k ↦ by
  simpa [hτ] using f.property (Subgroup.inclusion inf_le_left x) k

/-- **Restriction of coinduction to `K`.** For a representation `τ` of `H ∩ K` acting through `σ`,
restricting functions on `G` to `K` is a `K`-equivariant map from the coinduction
`σ.coind H.subtype`, restricted to `K`, to the coinduction of `τ` from `H ∩ K` to `K`. -/
def coindRes (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x)) :
    Representation.IntertwiningMap ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) where
  toFun f := ⟨f.val ∘ K.subtype, σ.comp_subtype_mem_coindV τ hτ f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' _ := rfl

variable {σ τ}

/-- `coindRes` restricts a function on `G` to `K`. -/
@[simp]
theorem coindRes_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (f : σ.coindV H.subtype) (k : K) :
    (coindRes σ τ hτ f).val k = f.val k :=
  (rfl)

/-- **A coinduced function is determined by its restriction to a supplement.** Under `G = H K`,
two functions in the coinduction `σ.coind H.subtype` with the same values on `K` are equal. -/
theorem coindRes_injective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Injective (coindRes σ τ hτ) := by
  intro f₁ f₂ hf
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 (hHK.symm ▸ Set.mem_univ g : g ∈ _)
  have hk' := congrArg (fun φ ↦ φ.val ⟨k, hk⟩) hf
  simp only [coindRes_apply] at hk'
  rw [← Subgroup.coe_mk H h hh, ← Subgroup.coe_subtype, f₁.property, f₂.property, hk']

/-- Two decompositions `h * k = h' * k'` with `h, h' ∈ H` and `k, k' ∈ K` give the same value
`σ h (φ k) = σ h' (φ k')` for an `(H ∩ K)`-covariant function `φ` on `K`. -/
private theorem apply_eq_of_mul_eq (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) {h h' : H} {k k' : K}
    (hkk : (h * k : G) = h' * k') : σ h (φ.val k) = σ h' (φ.val k') := by
  -- `h'⁻¹ * h = k' * k⁻¹` lies in `H ∩ K`
  have hx : (h' : G)⁻¹ * h = k' * (k : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hkk, mul_inv_cancel_right]
  let x : ↥(H ⊓ K) := ⟨h'⁻¹ * h, (h'⁻¹ * h).property, by simpa [hx] using (k' * k⁻¹).property⟩
  have hk' : k' = Subgroup.inclusion inf_le_right x * k := Subtype.ext (by simp [x, hx])
  have hh : h = h' * Subgroup.inclusion inf_le_left x := Subtype.ext (by simp [x])
  rw [hk', φ.property x k, hτ, hh, map_mul, mul_apply_eq_comp]

/-- **Extension from a supplement.** Under `G = H K`, every `(H ∩ K)`-covariant function on `K` is
the restriction of a function in the coinduction `σ.coind H.subtype`. -/
theorem coindRes_surjective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (coindRes σ τ hτ) := by
  classical
  intro φ
  have hdec (g : G) : ∃ hk : H × K, (hk.1 * hk.2 : G) = g := by
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 (hHK.symm ▸ Set.mem_univ g : g ∈ _)
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  -- extend by `h * k ↦ σ h (φ k)` along a chosen decomposition of each element
  let f : G → W := fun g ↦ σ (hdec g).choose.1 (φ.val (hdec g).choose.2)
  have hf (h : H) (k : K) : f (h * k) = σ h (φ.val k) :=
    apply_eq_of_mul_eq hτ φ (hdec _).choose_spec
  refine ⟨⟨f, fun h₀ g ↦ ?_⟩, Subtype.ext (funext fun k ↦ ?_)⟩
  · obtain ⟨⟨h, k⟩, rfl⟩ := hdec g
    simp only [Subgroup.coe_subtype]
    rw [← mul_assoc, ← Subgroup.coe_mul, hf, hf, map_mul, mul_apply_eq_comp]
  · simpa using hf 1 k

/-- Under `G = H K`, restriction to `K` is a bijection from the coinduction `σ.coind H.subtype` onto
the `(H ∩ K)`-covariant functions on `K`. -/
theorem coindRes_bijective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Bijective (coindRes σ τ hτ) :=
  ⟨coindRes_injective hτ hHK, coindRes_surjective hτ hHK⟩

variable (σ τ) in
/-- **Restriction of coinduction to a supplement.** If `G = H K`, restricting functions to `K`
identifies the coinduction `σ.coind H.subtype`, restricted to `K`, with the coinduction to `K` of a
representation `τ` of `H ∩ K` acting through `σ`. -/
noncomputable def coindResEquivOfMulEqUniv
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Representation.Equiv ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) :=
  { coindRes σ τ hτ,
    LinearEquiv.ofBijective (coindRes σ τ hτ).toLinearMap (coindRes_bijective hτ hHK) with }

/-- `coindResEquivOfMulEqUniv` restricts a function on `G` to `K`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (f : σ.coindV H.subtype) (k : K) :
    (coindResEquivOfMulEqUniv σ τ hτ hHK f).val k = f.val k :=
  (rfl)

/-- The isomorphism `coindResEquivOfMulEqUniv` is the restriction map `coindRes`. -/
theorem coe_coindResEquivOfMulEqUniv (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    ⇑(coindResEquivOfMulEqUniv σ τ hτ hHK) = coindRes σ τ hτ :=
  (rfl)

/-- The inverse of `coindResEquivOfMulEqUniv` extends an `(H ∩ K)`-covariant function `φ` on `K`
by `h * k ↦ σ h (φ k)`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_symm_apply_mul
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) (h : H) (k : K) :
    ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).val (h * k) = σ h (φ.val k) := by
  rw [← Subgroup.coe_subtype, ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).property,
    ← coindResEquivOfMulEqUniv_apply hτ hHK, Equiv.apply_symm_apply]

/-! ### Smooth vectors -/

section SmoothVectors

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Smooth vectors under restriction to an open subgroup.** For an open subgroup `K` of `G`, a
vector is smooth for the restriction of `ρ` to `K` exactly when it is smooth for `ρ`: its
stabilizer in `K` is open in `K` exactly when its stabilizer in `G` is open in `G`. -/
theorem mem_smoothVectors_comp_subtype_iff {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) (hK : IsOpen (K : Set G)) {v : V} :
    v ∈ smoothVectors (ρ.comp K.subtype) ↔ v ∈ ρ.smoothVectors := by
  rw [mem_smoothVectors_iff, mem_smoothVectors_iff, stabilizer_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage continuous_subtypeVal⟩
  -- the stabilizer in `G` contains the open subgroup `ρ.stabilizer v ⊓ K`
  refine Subgroup.isOpen_mono (inf_le_left : ρ.stabilizer v ⊓ K ≤ _) ?_
  convert hK.isOpenMap_subtypeVal _ h using 1
  ext g
  exact ⟨fun hg ↦ ⟨⟨g, hg.2⟩, hg.1, rfl⟩, by rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.property⟩⟩

/-- **Smoothness in the compact picture.** For an open subgroup `K` with `G = H K`, a function in
the coinduction `σ.coind H.subtype` is smooth for `G` exactly when its restriction to `K` is smooth
for `K`. -/
theorem coindRes_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) {f : σ.coindV H.subtype} :
    coindRes σ τ hτ f ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors ↔
      f ∈ (σ.coind H.subtype).smoothVectors := by
  rw [← coe_coindResEquivOfMulEqUniv hτ hHK, ← mem_smoothVectors_comp_subtype_iff _ hK,
    mem_smoothVectors_iff, mem_smoothVectors_iff, Equiv.stabilizer_apply]

/-- **Smoothness of the extension from the compact picture.** For an open subgroup `K` with
`G = H K`, the extension to `G` of an `(H ∩ K)`-covariant function `φ` on `K` is smooth for `G`
exactly when `φ` is smooth for `K`. -/
theorem coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    {φ : τ.coindV (Subgroup.inclusion inf_le_right)} :
    (coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ ∈ (σ.coind H.subtype).smoothVectors ↔
      φ ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors := by
  rw [← coindRes_mem_smoothVectors_iff hK hτ hHK, ← coe_coindResEquivOfMulEqUniv hτ hHK,
    Equiv.apply_symm_apply]

end SmoothVectors

end Representation
