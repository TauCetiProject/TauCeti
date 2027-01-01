/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Path.Map
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic

/-!
# The James map

Let `(X, x₀)` be a pointed space and `ΣX` its reduced suspension
(`TauCeti.ReducedSuspension`). The **James map** `J X → ΩΣX` sends a reduced word `x₁ ⋯ xₙ` of
the James reduced product to the concatenation of the meridians `s ↦ [xᵢ, s]` of its letters.
James proved that it is a weak homotopy equivalence when `X` is a connected CW complex; through it
the word-length filtration of `J X` computes the homology of `ΩΣX`, for instance the Pontryagin
ring of the loop space of a sphere.

On the Moore loop space `Ωᴹ(ΣX)` concatenation is strictly associative and unital, so the James
map can be taken to be a monoid homomorphism on the nose. This needs the letter of the basepoint,
the empty word, to go to the unit, the Moore loop of length zero, while the meridian through `x₀`
is the constant loop of length one. So the meridian through `x` is run in time `u x`, for a
continuous `u : X → ℝ≥0` vanishing exactly at the basepoint
(`TauCeti.ReducedSuspension.mooreMeridian`). The meridians through points near the basepoint stay
near the basepoint, so these Moore loops still depend continuously on `x`, also where their length
tends to zero. Such a function exists when the basepoint is a zero set, for instance
`u x = nndist x x₀` on a metric space, in particular on a sphere. Normalized to the unit interval,
the Moore meridian through `x` is the meridian through `x`, whatever `u`
(`TauCeti.ReducedSuspension.toPath_mooreMeridian`).

The James map (`TauCeti.JamesReducedProduct.jamesMap`) is the continuous monoid homomorphism
`J X → Ωᴹ(ΣX)` extending the Moore meridians, given by the universal property of the James reduced
product among topological monoids. It sends a word to the product of the Moore meridians of its
letters (`TauCeti.JamesReducedProduct.jamesMap_mk`), and the length of the image of a word is the
sum of the values of `u` at its letters (`TauCeti.JamesReducedProduct.length_jamesMap_mk`).
Up to homotopy through continuous monoid homomorphisms the James map does not depend on `u`
(`TauCeti.JamesReducedProduct.jamesMap_homotopicWith`), and it is natural in based maps
`g : X → Y`: its composite with `J g` is homotopic through continuous monoid homomorphisms to its
composite with the Moore loop map of `Σg`
(`TauCeti.JamesReducedProduct.jamesMap_comp_map_homotopicWith`).

The James map is injective (`TauCeti.JamesReducedProduct.jamesMap_injective`). The Moore meridian
through a point `x` other than the basepoint leaves the basepoint at time `0` and first returns to
it at time `u x`, passing through `[x, 1 / 2]` at time `u x / 2`
(`TauCeti.ReducedSuspension.mooreMeridian_apply_ne_basepoint`). So the image of a reduced word
determines its first letter, and, after cancelling the meridian through it, the rest of the word.

Restricted to the stage `J_r X` of the word-length filtration and normalized to the unit interval,
the James map is a map `J_r X → Ω(ΣX)` (`TauCeti.JamesReducedProduct.filtrationJamesMap`).

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

open scoped unitInterval NNReal

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

namespace ReducedSuspension

/-- The meridian through `x` as a Moore loop of length `ℓ`; for `ℓ = 0` it is the unit. -/
private def meridianOfLength (x : X) (ℓ : ℝ≥0) :
    MooreLoopSpace (ReducedSuspension X x₀) basepoint :=
  ⟨(meridian x).toMoorePath.rescale ℓ, by simp, by
    rcases eq_or_ne ℓ 0 with h | h
    · rw [h, MoorePath.rescale_zero, MoorePath.target_refl, Path.source_toMoorePath]
    · rw [MoorePath.target_rescale _ h, Path.target_toMoorePath]⟩

/-- The meridian run in time `ℓ` is a Moore loop of length `ℓ`. -/
private theorem length_meridianOfLength (x : X) (ℓ : ℝ≥0) :
    (meridianOfLength (x₀ := x₀) x ℓ).length = ℓ := by
  rw [← MooreLoopSpace.length_toMoorePath]
  exact MoorePath.length_rescale _ _

private theorem meridianOfLength_zero (x : X) : meridianOfLength (x₀ := x₀) x 0 = 1 :=
  MooreLoopSpace.ext <| by simp [meridianOfLength, MoorePath.rescale_zero]

/-- A family of meridians run in continuously varying times is continuous, also where the time
vanishes, provided the meridians run in time zero are the ones through the basepoint. -/
private theorem continuous_meridianOfLength {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    {ℓ : Y → ℝ≥0} (hf : Continuous f) (hℓ : Continuous ℓ) (h : ∀ y, ℓ y = 0 → f y = x₀) :
    Continuous fun y ↦ meridianOfLength (x₀ := x₀) (f y) (ℓ y) :=
  MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    Continuous.moorePath_rescale_of_forall_eq_source
      (Path.continuous_toMoorePath.comp (meridian.continuous.comp hf)) hℓ
      fun y hy t ↦ by simp [h y hy, meridian_basepoint]

/-- The **Moore meridian** through `x`, run in time `u x`: the meridian `s ↦ [x, s]` of the
reduced suspension as a Moore loop of length `u x` at the basepoint. For a continuous
`u : X → ℝ≥0` vanishing only at the basepoint, it depends continuously on `x`; if moreover
`u x₀ = 0`, the Moore meridian through the basepoint is the unit
(`TauCeti.ReducedSuspension.mooreMeridian_basepoint`). -/
def mooreMeridian (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 → x = x₀) :
    C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint) where
  toFun x := meridianOfLength x (u x)
  continuous_toFun := continuous_meridianOfLength continuous_id u.continuous hu

private theorem mooreMeridian_eq_meridianOfLength (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 → x = x₀)
    (x : X) : mooreMeridian u hu x = meridianOfLength x (u x) :=
  (rfl)

variable (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 → x = x₀)

@[simp]
theorem toMoorePath_mooreMeridian (x : X) :
    (mooreMeridian u hu x).toMoorePath = (meridian x).toMoorePath.rescale (u x) :=
  (rfl)

@[simp]
theorem length_mooreMeridian (x : X) : (mooreMeridian u hu x).length = u x :=
  length_meridianOfLength x (u x)

/-- The Moore meridian through `x` at time `t` is the point `[x, t / u x]`, stopped at the
basepoint from time `u x` on (with `t / 0 = 0`). -/
theorem mooreMeridian_apply (x : X) (t : ℝ≥0) :
    (mooreMeridian u hu x).toMoorePath t = mk (x, Set.projIcc 0 1 zero_le_one (t / u x : ℝ≥0)) := by
  rw [toMoorePath_mooreMeridian, MoorePath.rescale_apply, Path.toMoorePath_apply,
    Path.length_toMoorePath, one_mul]
  rcases le_total (t / u x : ℝ≥0) 1 with h | h
  · have hmem : ((t / u x : ℝ≥0) : ℝ) ∈ Set.Icc 0 1 := ⟨(t / u x).val_nonneg, mod_cast h⟩
    rw [Path.extend_apply _ hmem, Set.projIcc_of_mem _ hmem, meridian_apply]
  · rw [Path.extend_of_one_le _ (mod_cast h), Set.projIcc_of_right_le _ (mod_cast h)]
    exact (mk_one x).symm

/-- The Moore meridian through the basepoint, run in time zero, is the unit of the Moore loop
space. -/
theorem mooreMeridian_basepoint (h₀ : u x₀ = 0) : mooreMeridian u hu x₀ = 1 := by
  rw [mooreMeridian_eq_meridianOfLength, h₀, meridianOfLength_zero]

/-- Strictly between the times `0` and `u x`, the Moore meridian through a point `x` is away from
the basepoint. -/
theorem mooreMeridian_apply_ne_basepoint {x : X} (hx : x ≠ x₀) {t : ℝ≥0} (h₀ : 0 < t)
    (h₁ : t < u x) : (mooreMeridian u hu x).toMoorePath t ≠ basepoint := by
  have hpos : 0 < t / u x := div_pos h₀ (h₀.trans h₁)
  have hlt : t / u x < 1 := (div_lt_one (h₀.trans h₁)).2 h₁
  have hmem : ((t / u x : ℝ≥0) : ℝ) ∈ Set.Icc 0 1 := ⟨(t / u x).coe_nonneg, mod_cast hlt.le⟩
  rw [mooreMeridian_apply, Ne, mk_eq_basepoint_iff, mem_reducedSuspensionLocus,
    Set.projIcc_of_mem _ hmem]
  rintro (h | h | h)
  · exact hx h
  · exact hpos.ne' (NNReal.coe_eq_zero.1 (Set.Icc.coe_eq_zero.2 h))
  · exact hlt.ne (NNReal.coe_eq_one.1 (Set.Icc.coe_eq_one.2 h))

/-- Normalized to the unit interval, the Moore meridian through `x` is the meridian through `x`,
whatever the length `u x`. -/
@[simp]
theorem toPath_mooreMeridian (x : X) : (mooreMeridian u hu x).toPath = meridian x := by
  rcases eq_or_ne (u x) 0 with h | h
  · obtain rfl := hu x h
    rw [mooreMeridian_basepoint u hu h, MooreLoopSpace.toPath_one, meridian_basepoint]
  · ext s
    simp [MoorePath.rescale_apply, h]

/-- The Moore meridian through `x`, run in time `u x`, is sent by `Σg` to the meridian through
`g x`, run in the same time. -/
private theorem map_mooreMeridian {Y : Type*} [TopologicalSpace Y] {y₀ : Y} (g : C(X, Y))
    (hg : g x₀ = y₀) (x : X) :
    MooreLoopSpace.map (map g hg) (map_basepoint g hg) (mooreMeridian u hu x) =
      meridianOfLength (g x) (u x) :=
  MooreLoopSpace.ext <| by
    rw [MooreLoopSpace.toMoorePath_map, toMoorePath_mooreMeridian, MoorePath.map_rescale]
    congr 1
    exact MoorePath.ext (by simp) fun t ↦ by simp [Path.toMoorePath_apply, meridian_map g hg]

end ReducedSuspension

namespace JamesReducedProduct

open ReducedSuspension

variable (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)

/-- The **James map** `J X → Ωᴹ(ΣX)` from the James reduced product of `(X, x₀)` to the Moore loop
space of its reduced suspension: the continuous monoid homomorphism sending a reduced word
`x₁ ⋯ xₙ` to the concatenation of the Moore meridians through `x₁, …, xₙ`, the meridian through
`x` being run in time `u x`. -/
def jamesMap :
    JamesReducedProduct X x₀ →ₜ* MooreLoopSpace (ReducedSuspension X x₀) basepoint :=
  lift (mooreMeridian u fun x ↦ (hu x).1) (mooreMeridian_basepoint _ _ ((hu x₀).2 rfl))

@[simp]
theorem jamesMap_letter (x : X) :
    jamesMap u hu (letter x : JamesReducedProduct X x₀) = mooreMeridian u (fun x ↦ (hu x).1) x :=
  lift_letter _ _ x

/-- The James map sends a word to the product of the Moore meridians of its letters. -/
@[simp]
theorem jamesMap_mk {n : ℕ} (v : Fin n → X) :
    jamesMap u hu (mk v : JamesReducedProduct X x₀) =
      (List.ofFn fun i ↦ mooreMeridian u (fun x ↦ (hu x).1) (v i)).prod :=
  lift_mk _ _ v

/-- The James map is the only continuous monoid homomorphism extending the Moore meridians. -/
theorem eq_jamesMap {f : JamesReducedProduct X x₀ →ₜ* MooreLoopSpace (ReducedSuspension X x₀)
    basepoint} (hf : ∀ x ≠ x₀, f (letter x) = mooreMeridian u (fun x ↦ (hu x).1) x) :
    f = jamesMap u hu :=
  lift_unique _ _ hf

/-- The image under the James map of a word `x₁ ⋯ xₙ` is a Moore loop of length
`u x₁ + ⋯ + u xₙ`. -/
theorem length_jamesMap_mk {n : ℕ} (v : Fin n → X) :
    (jamesMap u hu (mk v : JamesReducedProduct X x₀)).length = ∑ i, u (v i) := by
  simp [MooreLoopSpace.length_list_prod, List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- Normalized to the unit interval, the image of a one-letter word under the James map is the
meridian through its letter. -/
theorem toPath_jamesMap_letter (x : X) :
    (jamesMap u hu (letter x : JamesReducedProduct X x₀)).toPath = meridian x := by
  rw [jamesMap_letter, toPath_mooreMeridian]

/-- Two continuous monoid homomorphisms `J X → Ωᴹ(ΣY)` sending each letter `x` to the meridian
through `f x`, run in times `ℓ x` and `ℓ' x` respectively, are homotopic through continuous monoid
homomorphisms. -/
private theorem homotopic_of_letter_eq_meridianOfLength {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {f : C(X, Y)} {ℓ ℓ' : C(X, ℝ≥0)} (hℓ : ∀ x, ℓ x = 0 → f x = y₀)
    (hℓ' : ∀ x, ℓ' x = 0 → f x = y₀)
    {φ ψ : JamesReducedProduct X x₀ →ₜ* MooreLoopSpace (ReducedSuspension Y y₀) basepoint}
    (hφ : ∀ x, φ (letter x) = meridianOfLength (f x) (ℓ x))
    (hψ : ∀ x, ψ (letter x) = meridianOfLength (f x) (ℓ' x)) :
    φ.toContinuousMap.HomotopicWith ψ.toContinuousMap
      (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) := by
  -- The letter of the basepoint is the unit, so its meridians are run in time zero.
  have hlength : ∀ {ℓ : C(X, ℝ≥0)} {φ : JamesReducedProduct X x₀ →ₜ* MooreLoopSpace
      (ReducedSuspension Y y₀) basepoint}, (∀ x, φ (letter x) = meridianOfLength (f x) (ℓ x)) →
      ℓ x₀ = 0 := fun {ℓ φ} hφ ↦ by
    have h := congrArg MooreLoopSpace.length
      ((hφ x₀).symm.trans (by rw [letter_basepoint, map_one]))
    rwa [length_meridianOfLength, MooreLoopSpace.length_one] at h
  -- The times of the meridians at the stage `t` of the homotopy.
  let v : X × I → ℝ≥0 := fun p ↦ unitInterval.toNNReal (σ p.2) * ℓ p.1 +
    unitInterval.toNNReal p.2 * ℓ' p.1
  have hv0 : ∀ p, v p = 0 → f p.1 = y₀ := fun p hp ↦ by
    obtain ⟨h, h'⟩ := add_eq_zero.1 hp
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h' with h' | h'
      · have h₁ := congrArg NNReal.toReal h
        have h₂ := congrArg NNReal.toReal h'
        simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, NNReal.coe_zero] at h₁ h₂
        linarith
      · exact hℓ' _ h'
    · exact hℓ _ h
  -- The meridians at all stages, as a map into the topological monoid of paths of Moore loops.
  let G : C(X, C(I, MooreLoopSpace (ReducedSuspension Y y₀) basepoint)) :=
    ContinuousMap.curry ⟨fun p ↦ meridianOfLength (f p.1) (v p),
      continuous_meridianOfLength (f.continuous.comp continuous_fst) (by fun_prop) hv0⟩
  have hG : G x₀ = 1 := ContinuousMap.ext fun t ↦ by
    simp [G, v, hlength hφ, hlength hψ, meridianOfLength_zero]
  -- At the stage `t`, the homotopy is the monoid homomorphism extending the meridians at `t`.
  have hH : ∀ (t : I) (χ : JamesReducedProduct X x₀ →* MooreLoopSpace (ReducedSuspension Y y₀)
      basepoint), (∀ x, χ (letter x) = meridianOfLength (f x) (v (x, t))) →
      ∀ w, lift G hG w t = χ w := fun t χ hχ w ↦ by
    have h : ((Pi.evalMonoidHom _ t).comp (FunLike.coeMonoidHom _)).comp
        (lift G hG).toMonoidHom = χ :=
      monoidHom_ext fun x _ ↦ by simp [G, hχ x]
    exact DFunLike.congr_fun h w
  refine ⟨{ toFun := fun p ↦ lift G hG p.2 p.1
            continuous_toFun := ContinuousEval.continuous_eval.comp
              (((lift G hG).continuous.comp continuous_snd).prodMk continuous_fst)
            map_zero_left := fun w ↦ hH 0 φ.toMonoidHom (fun x ↦ by simp [v, hφ x]) w
            map_one_left := fun w ↦ hH 1 ψ.toMonoidHom (fun x ↦ by simp [v, hψ x]) w
            prop' := fun t ↦ ⟨{ ((Pi.evalMonoidHom _ t).comp (FunLike.coeMonoidHom _)).comp
                (lift G hG).toMonoidHom with
              continuous_toFun := (continuous_eval_const t).comp
                (lift G hG).continuous }, rfl⟩ }⟩

/-- **The James map does not depend on the choice of times up to homotopy**: for two continuous
functions `u` and `u'` vanishing exactly at the basepoint, the James maps they define are
homotopic through continuous monoid homomorphisms. -/
theorem jamesMap_homotopicWith (u' : C(X, ℝ≥0)) (hu' : ∀ x, u' x = 0 ↔ x = x₀) :
    (jamesMap u hu).toContinuousMap.HomotopicWith (jamesMap u' hu').toContinuousMap
      (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) :=
  homotopic_of_letter_eq_meridianOfLength (f := .id X) (fun x ↦ (hu x).1) (fun x ↦ (hu' x).1)
    (fun x ↦ by simp [mooreMeridian_eq_meridianOfLength])
    (fun x ↦ by simp [mooreMeridian_eq_meridianOfLength])

/-- **The James map is natural up to homotopy**: for a based continuous map `g : X → Y`, the two
composites `J X → J Y → Ωᴹ(ΣY)` and `J X → Ωᴹ(ΣX) → Ωᴹ(ΣY)` of the James maps with `J g` and with
the Moore loop map of `Σg` are homotopic through continuous monoid homomorphisms, whatever the times
`u` on `X` and `u'` on `Y` chosen for the two James maps. -/
theorem jamesMap_comp_map_homotopicWith {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (g : C(X, Y))
    (hg : g x₀ = y₀) (u' : C(Y, ℝ≥0)) (hu' : ∀ y, u' y = 0 ↔ y = y₀) :
    ((jamesMap u' hu').comp (map g hg)).toContinuousMap.HomotopicWith
      ((MooreLoopSpace.map (ReducedSuspension.map g hg) (map_basepoint g hg)).comp
        (jamesMap u hu)).toContinuousMap (· ∈ Set.range ContinuousMonoidHom.toContinuousMap) :=
  homotopic_of_letter_eq_meridianOfLength (f := g) (ℓ := u'.comp g)
    (fun x ↦ (hu' (g x)).1) (fun x hx ↦ by rw [(hu x).1 hx, hg])
    (fun x ↦ by simp [mooreMeridian_eq_meridianOfLength])
    (fun x ↦ by simp [map_mooreMeridian])

/-! ### Injectivity of the James map -/

/-- If a Moore meridian through `x` followed by a loop is a Moore meridian through `x'` followed by
a loop, for points `x` and `x'` other than the basepoint, then `u x ≤ u x'`: if `u x' < u x`, at
the time `u x'` the second is at the basepoint, at the end of the meridian through `x'`, while the
first is still inside the meridian through `x`. -/
private theorem le_of_mooreMeridian_mul_eq {x x' : X} (hx : x ≠ x₀) (hx' : x' ≠ x₀)
    {δ δ' : MooreLoopSpace (ReducedSuspension X x₀) basepoint}
    (h : mooreMeridian u (fun x ↦ (hu x).1) x * δ = mooreMeridian u (fun x ↦ (hu x).1) x' * δ') :
    u x ≤ u x' := by
  by_contra hlt
  rw [not_le] at hlt
  have h' := congrArg (fun γ : MooreLoopSpace _ _ ↦ γ.toMoorePath (u x')) h
  rw [MooreLoopSpace.toMoorePath_mul_apply_of_le _ _ (by simpa using hlt.le),
    MooreLoopSpace.toMoorePath_mul_apply_of_le _ _ (by simp)] at h'
  refine mooreMeridian_apply_ne_basepoint u _ hx
    (pos_of_ne_zero fun h₀ ↦ hx' ((hu x').1 h₀)) hlt (h'.trans ?_)
  rw [← length_mooreMeridian u (fun x ↦ (hu x).1) x']
  exact MooreLoopSpace.toMoorePath_apply_length _

/-- A Moore meridian through a point other than the basepoint followed by a loop determines the
point and the loop. -/
private theorem eq_and_eq_of_mooreMeridian_mul_eq {x x' : X} (hx : x ≠ x₀) (hx' : x' ≠ x₀)
    {δ δ' : MooreLoopSpace (ReducedSuspension X x₀) basepoint}
    (h : mooreMeridian u (fun x ↦ (hu x).1) x * δ = mooreMeridian u (fun x ↦ (hu x).1) x' * δ') :
    x = x' ∧ δ = δ' := by
  have hL : u x = u x' :=
    le_antisymm (le_of_mooreMeridian_mul_eq u hu hx hx' h)
      (le_of_mooreMeridian_mul_eq u hu hx' hx h.symm)
  have hpos : 0 < u x := pos_of_ne_zero fun h₀ ↦ hx ((hu x).1 h₀)
  -- Halfway through the meridians, the two loops are at `[x, 1 / 2]` and at `[x', 1 / 2]`.
  have h' := congrArg (fun γ : MooreLoopSpace _ _ ↦ γ.toMoorePath (u x / 2)) h
  rw [MooreLoopSpace.toMoorePath_mul_apply_of_le _ _ (by simp),
    MooreLoopSpace.toMoorePath_mul_apply_of_le _ _ (by simp [hL])] at h'
  have hne := mooreMeridian_apply_ne_basepoint u (fun x ↦ (hu x).1) hx (half_pos hpos)
    (half_lt_self hpos)
  rw [mooreMeridian_apply] at h' hne
  rw [mooreMeridian_apply, ← hL, mk_eq_mk_iff] at h'
  obtain rfl : x = x' := by
    rcases h' with h' | ⟨h', -⟩
    · exact congrArg Prod.fst h'
    · exact absurd (mk_eq_basepoint h') hne
  exact ⟨rfl, mul_left_cancel h⟩

/-- Only the empty word is sent by the James map to the unit: the image of a word with a letter
`x ≠ x₀` has positive length. -/
private theorem eq_one_of_jamesMap_eq_one {w : JamesReducedProduct X x₀}
    (h : jamesMap u hu w = 1) : w = 1 := by
  induction w using induction_on with
  | one => rfl
  | letter_mul x hx w _ =>
    have h' := congrArg MooreLoopSpace.length h
    rw [map_mul, jamesMap_letter, MooreLoopSpace.length_mul, length_mooreMeridian,
      MooreLoopSpace.length_one] at h'
    exact absurd ((hu x).1 (add_eq_zero.1 h').1) hx

/-- **The James map is injective**: a reduced word is determined by its image, the concatenation
of the Moore meridians through its letters. -/
theorem jamesMap_injective : Function.Injective (jamesMap u hu : JamesReducedProduct X x₀ → _) := by
  intro w
  induction w using induction_on with
  | one => exact fun w' h ↦ (eq_one_of_jamesMap_eq_one u hu (h.symm.trans (map_one _))).symm
  | letter_mul x hx w ih =>
    intro w' h
    induction w' using induction_on with
    | one =>
      exact eq_one_of_jamesMap_eq_one u hu (h.trans (map_one _))
    | letter_mul x' hx' w' _ =>
      rw [map_mul, map_mul, jamesMap_letter, jamesMap_letter] at h
      obtain ⟨rfl, hw⟩ := eq_and_eq_of_mooreMeridian_mul_eq u hu hx hx' h
      rw [ih hw]

/-! ### The stages of the word-length filtration -/

/-- The restriction `J_r X → Ω(ΣX)` of the James map to the `r`-th stage of the word-length
filtration, with values in the loops parametrized by the unit interval. -/
def filtrationJamesMap (r : ℕ) :
    C(filtration X x₀ r, Path (basepoint : ReducedSuspension X x₀) basepoint) :=
  (MooreLoopSpace.homotopyEquivPath _).toFun.comp
    ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration X x₀ r)))

/-- The map `J_r X → Ω(ΣX)` is the restriction of the James map to `J_r X` followed by the
comparison of Moore loops with loops. -/
theorem filtrationJamesMap_def (r : ℕ) :
    filtrationJamesMap u hu r = (MooreLoopSpace.homotopyEquivPath _).toFun.comp
      ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration X x₀ r))) := (rfl)

@[simp]
theorem filtrationJamesMap_apply {r : ℕ} (w : filtration X x₀ r) :
    filtrationJamesMap u hu r w = (jamesMap u hu w.val).toPath :=
  MooreLoopSpace.homotopyEquivPath_apply _

/-- The map `J_r X → Ω(ΣX)` sends the empty word to the constant loop. -/
theorem filtrationJamesMap_one (r : ℕ) :
    filtrationJamesMap u hu r ⟨1, one_mem_filtration r⟩ = Path.refl _ := by
  rw [filtrationJamesMap_apply, map_one, MooreLoopSpace.toPath_one]

/-- The maps `J_r X → Ω(ΣX)` are compatible with the inclusions of the stages. -/
theorem filtrationJamesMap_comp_inclusion {r s : ℕ} (h : r ≤ s) :
    (filtrationJamesMap u hu s).comp (.inclusion (filtration_monotone h)) =
      filtrationJamesMap u hu r := (rfl)

end JamesReducedProduct

end TauCeti
