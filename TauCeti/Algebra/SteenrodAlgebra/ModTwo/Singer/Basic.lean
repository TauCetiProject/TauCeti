/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Basic
import TauCeti.Algebra.Module.ZMod.Sign
import TauCeti.Algebra.SteenrodAlgebra.Singer.Expansion

/-!
# The Singer construction at the prime 2

Let `M` be a module over the mod 2 Steenrod algebra. The *Singer construction* `R₊(M)` is the
suspension of `𝔽₂[x, x⁻¹] ⊗ M`, where `x` has degree one, with the action

`Sq^s (x^r ⊗ a) = ∑_{j ≤ s / 2} (r - j choose s - 2 j) x^(r + s - j) ⊗ Sq^j a`,

in which the binomial coefficients have integral upper argument. It comes with a natural linear map
`ε : R₊(M) → M`, the augmentation, given by `ε (x^r ⊗ a) = Sq^(r + 1) a` for `r ≥ -1` and by `0`
for `r < -1`. This file constructs the action on `R₊(M)` and `ε`, and shows that `R₊` is an exact
functor. The underlying group `TauCeti.SingerModule M`, which is the same at every prime, its
elements `x^r ⊗ a = TauCeti.SingerModule.single r a` and its grading
`TauCeti.SingerModule.grading` are in `TauCeti.Algebra.SteenrodAlgebra.Singer.Basic`. The modules
here need neither a grading nor an instability or finiteness condition: the sum above is finite for
every `M`.

When `M` is graded, so is `R₊(M)`, with `x^r ⊗ a` in degree `r + 1 + |a|`; the summand `1` is the
suspension. The squares raise degrees as they should, and `ε` preserves them.

## Main definitions

* `TauCeti.SingerModule.ModTwo.instModule`: the action of the mod 2 Steenrod algebra on the group
  `TauCeti.SingerModule M` of finite sums of terms `x^r ⊗ a`.
* `TauCeti.SingerModule.ModTwo.map`: functoriality.
* `TauCeti.SingerModule.ModTwo.augmentation`: the augmentation `ε`.

## Main results

* `TauCeti.SingerModule.ModTwo.steenrodSq_smul_single`: Singer's formula for the action.
* `TauCeti.SingerModule.ModTwo.steenrodSq_smul_single_zmod`: the action on `R₊(𝔽₂)`.
* `TauCeti.SingerModule.ModTwo.map_exact`: the Singer construction preserves exact sequences.
* `TauCeti.SingerModule.ModTwo.augmentation_map`: the augmentation is natural.
* `TauCeti.SingerModule.ModTwo.augmentation_surjective`: the augmentation is surjective.
* `TauCeti.SingerModule.ModTwo.map_augmentation_grading`: the augmentation is surjective in every
  degree.

## The proof

That Singer's formula satisfies the Adem relations is the case `p = 2` of the results of
`TauCeti.Algebra.SteenrodAlgebra.Singer.Expansion`: the expansion
`x^r ⊗ a ↦ ∑_j x^(r - j) ⊗ Sq^j a` embeds `R₊(M)` into a group of series and takes Singer's formula
to the action given by the Cartan formula, with `Sq^i x^q = (q choose i) x^(q + i)`. The
augmentation is the coefficient of `x⁻¹` of the expansion. It is linear because
`(-1 - i choose i)` is even for `i > 0`.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Finset ModTwoSteenrodAlgebra

variable {M N P : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] [AddCommGroup N]
  [Module ModTwoSteenrodAlgebra N] [AddCommGroup P] [Module ModTwoSteenrodAlgebra P]

namespace SingerModule

namespace ModTwo

/-- The operators `Sq^i` on a module. -/
private def sqAddHom (M : Type*) [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] (i : ℕ) :
    M →+ M :=
  DistribSMul.toAddMonoidHom M (steenrodSq i)

private theorem isAdemFamily_sqAddHom (a : M) :
    IsAdemFamily 2 fun i j ↦ sqAddHom M i (sqAddHom M j a) := by
  simpa [sqAddHom] using isAdemFamily_steenrodSq_smul a

/-- The additive map given by Singer's formula for `Sq^s (x^r ⊗ a)`. -/
private def sqHom (s : ℕ) : SingerModule M →+ SingerModule M := singerHom 2 1 (sqAddHom M) s

private theorem sqHom_single (s : ℕ) (r : ℤ) (a : M) :
    sqHom s (single r a) = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (r - j) (s - 2 * j) • single (r + s - j) (steenrodSq j • a) := by
  simp [sqHom, sqAddHom]

/-- The map `x^r ⊗ a ↦ ∑ x^(r-j) ⊗ Sq^j a` into series which may be infinite in the
negative direction. -/
private def toSeries : SingerModule M →+ (ℤ → M) := expansion 1 (sqAddHom M)

private theorem toSeries_injective : Function.Injective (toSeries (M := M)) :=
  expansion_injective fun a b h ↦ by simpa [sqAddHom] using h

private theorem toSeries_single (r m : ℤ) (a : M) :
    toSeries (single r a) m = if m ≤ r then steenrodSq (r - m).toNat • a else 0 := by
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule ModTwoSteenrodAlgebra.two_nsmul_eq_zero
  simp [toSeries, expansion_single, sqAddHom, ZModModule.neg_one_pow_zsmul]

private theorem toSeries_sqHom (s : ℕ) (v : SingerModule M) :
    toSeries (sqHom s v) = cartanHom 2 1 (sqAddHom M) s (toSeries v) :=
  expansion_singerHom one_ne_zero ModTwoSteenrodAlgebra.two_nsmul_eq_zero isAdemFamily_sqAddHom s v

private theorem two_nsmul_eq_zero' (v : SingerModule M) : 2 • v = 0 :=
  ext fun r ↦ by rw [map_nsmul, ModTwoSteenrodAlgebra.two_nsmul_eq_zero, map_zero]

private theorem sqHom_zero (v : SingerModule M) : sqHom 0 v = v := by
  suffices h : (sqHom 0 : SingerModule M →+ _) = .id _ from DFunLike.congr_fun h v
  exact addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by simp [sqHom_single]

private theorem isAdemFamily_sqHom (v : SingerModule M) :
    IsAdemFamily 2 fun i j ↦ sqHom i (sqHom j v) :=
  .of_map_injective toSeries_injective <| by
    simpa only [toSeries_sqHom] using isAdemFamily_cartanHom one_ne_zero
      ModTwoSteenrodAlgebra.two_nsmul_eq_zero isAdemFamily_sqAddHom (toSeries v)

/-- The Singer construction of a module over the mod 2 Steenrod algebra is a module over the mod 2
Steenrod algebra. The action is given by `TauCeti.SingerModule.ModTwo.steenrodSq_smul_single`. -/
@[no_expose] instance instModule : Module ModTwoSteenrodAlgebra (SingerModule M) :=
  moduleOfSteenrodSq two_nsmul_eq_zero' sqHom sqHom_zero isAdemFamily_sqHom

private theorem steenrodSq_smul_eq (s : ℕ) (v : SingerModule M) : steenrodSq s • v = sqHom s v :=
  moduleOfSteenrodSq_steenrodSq_smul _ _ _ _ s v

/-- **Singer's formula** for the action of the Steenrod squares on `x^r ⊗ a`. -/
theorem steenrodSq_smul_single (s : ℕ) (r : ℤ) (a : M) :
    steenrodSq s • single r a = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (r - j) (s - 2 * j) • single (r + s - j) (steenrodSq j • a) :=
  (steenrodSq_smul_eq s _).trans (sqHom_single s r a)

/-- The coefficients of `Sq^s v`, for an arbitrary element `v` of the Singer module. -/
theorem coeff_steenrodSq_smul (s : ℕ) (t : ℤ) (v : SingerModule M) :
    coeff t (steenrodSq s • v) = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (t - s) (s - 2 * j) • steenrodSq j • coeff (t - s + j) v := by
  rw [steenrodSq_smul_eq, sqHom, coeff_singerHom _ two_pos one_ne_zero]
  simp [sqAddHom]

/-- If all squares of positive degree vanish on `a`, then the squares act on `x^r ⊗ a` as they do on
the power `x^r`, by `Sq^s x^r = (r choose s) x^(r + s)`. -/
theorem steenrodSq_smul_single_of_forall {a : M} (ha : ∀ i, 0 < i → steenrodSq i • a = 0) (s : ℕ)
    (r : ℤ) : steenrodSq s • single r a = Ring.choose r s • single (r + s) a := by
  rw [steenrodSq_smul_single, sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [ha j (Nat.pos_of_ne_zero hj), map_zero, smul_zero]
  · simp

/-- **The squares on `R₊(𝔽₂)`**: `Sq^s (x^r ⊗ a) = (r choose s) x^(r + s) ⊗ a`. -/
@[simp]
theorem steenrodSq_smul_single_zmod (s : ℕ) (r : ℤ) (a : ZMod 2) :
    steenrodSq s • single r a = Ring.choose r s • single (r + s) a :=
  steenrodSq_smul_single_of_forall (fun _ hi ↦ steenrodSq_smul_zmod hi.ne' a) s r

/-! ### Functoriality -/

/-- The linear map between Singer constructions induced by a linear map, `x^r ⊗ a ↦ x^r ⊗ f a`. -/
def map (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    SingerModule M →ₗ[ModTwoSteenrodAlgebra] SingerModule N :=
  linearMapOfSteenrodSq (mapAddHom f.toAddMonoidHom) fun s v ↦ ext fun t ↦ by
    simp only [coeff_steenrodSq_smul, coeff_mapAddHom, LinearMap.toAddMonoidHom_coe, map_sum,
      map_zsmul, map_smul]

/-- The induced map is `mapAddHom` as a function. -/
theorem coe_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    ⇑(map f) = mapAddHom f.toAddMonoidHom :=
  funext fun v ↦ by rw [map, linearMapOfSteenrodSq_apply]

@[simp]
theorem coeff_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) (r : ℤ) (v : SingerModule M) :
    coeff r (map f v) = f (coeff r v) := by
  rw [coe_map, coeff_mapAddHom, LinearMap.toAddMonoidHom_coe]

@[simp]
theorem map_single (f : M →ₗ[ModTwoSteenrodAlgebra] N) (r : ℤ) (a : M) :
    map f (single r a) = single r (f a) := by
  rw [coe_map, mapAddHom_single, LinearMap.toAddMonoidHom_coe]

/-- The induced maps commute with the shifts. -/
@[simp]
theorem map_shift (f : M →ₗ[ModTwoSteenrodAlgebra] N) (t : ℤ) (v : SingerModule M) :
    map f (shift t v) = shift t (map f v) := by
  rw [coe_map, mapAddHom_shift]

@[simp]
theorem map_id : map (LinearMap.id : M →ₗ[ModTwoSteenrodAlgebra] M) = LinearMap.id :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction is compatible with composition. -/
theorem map_comp (g : N →ₗ[ModTwoSteenrodAlgebra] P) (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    map (g ∘ₗ f) = map g ∘ₗ map f :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction is additive on linear maps. -/
protected theorem map_add (f g : M →ₗ[ModTwoSteenrodAlgebra] N) : map (f + g) = map f + map g :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction preserves injective maps. -/
theorem map_injective {f : M →ₗ[ModTwoSteenrodAlgebra] N} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  rw [coe_map]
  exact mapAddHom_injective hf

/-- The Singer construction preserves surjective maps. -/
theorem map_surjective {f : M →ₗ[ModTwoSteenrodAlgebra] N} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  rw [coe_map]
  exact mapAddHom_surjective hf

/-- The Singer construction preserves exact sequences. -/
theorem map_exact {f : M →ₗ[ModTwoSteenrodAlgebra] N} {g : N →ₗ[ModTwoSteenrodAlgebra] P}
    (h : Function.Exact f g) : Function.Exact (map f) (map g) := by
  rw [coe_map, coe_map]
  exact mapAddHom_exact h

/-! ### Augmentation -/

/-- The augmentation `ε : R₊(M) → M` of the Singer construction, given by
`ε (x^r ⊗ a) = Sq^(r + 1) a` for `r ≥ -1` and by `0` for `r < -1`. -/
def augmentation : SingerModule M →ₗ[ModTwoSteenrodAlgebra] M :=
  linearMapOfSteenrodSq ((Pi.evalAddMonoidHom _ (-1)).comp toSeries) fun s v ↦ by
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, steenrodSq_smul_eq,
      toSeries_sqHom, cartanHom_apply_of_ediv_eq_neg_one _ (Int.ediv_one (-1)) s
        ModTwoSteenrodAlgebra.two_nsmul_eq_zero]
    simp [sqAddHom]

/-- The values of the augmentation on the elements `x^r ⊗ a`. -/
theorem augmentation_single (r : ℤ) (a : M) :
    augmentation (single r a) = if -1 ≤ r then steenrodSq (r + 1).toNat • a else 0 := by
  rw [augmentation, linearMapOfSteenrodSq_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, toSeries_single, sub_neg_eq_add]

/-- The map `a ↦ x⁻¹ ⊗ a` is a section of the augmentation. It is not linear in general. -/
@[simp]
theorem augmentation_single_neg_one (a : M) : augmentation (single (-1) a) = a := by
  simp [augmentation_single]

/-- The augmentation is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation (M := M)) := fun a ↦
  ⟨single (-1) a, augmentation_single_neg_one a⟩

/-- The augmentation is natural. -/
theorem augmentation_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) (v : SingerModule M) :
    augmentation (map f v) = f (augmentation v) := by
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single r a => simp only [map_single, augmentation_single, apply_ite f, map_smul, map_zero]

/-- Naturality of the augmentation as an equation of linear maps. -/
theorem augmentation_comp_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    augmentation ∘ₗ map f = f ∘ₗ augmentation :=
  LinearMap.ext (augmentation_map f)

/-- A surjective map `M → N` induces a surjective map between the kernels of the augmentations
`R₊(M) → M` and `R₊(N) → N`. -/
theorem exists_mem_ker_augmentation_map_eq {p : M →ₗ[ModTwoSteenrodAlgebra] N}
    (hp : Function.Surjective p) {v : SingerModule N} (hv : v ∈ LinearMap.ker augmentation) :
    ∃ w ∈ LinearMap.ker (augmentation (M := M)), map p w = v := by
  obtain ⟨u, rfl⟩ := map_surjective hp v
  rw [LinearMap.mem_ker, augmentation_map] at hv
  exact ⟨u - single (-1) (augmentation u), by simp, by simp [hv]⟩

/-! ### Compatibility with gradings -/

section Grading

variable {ℳ : ℤ → AddSubgroup M} {d : ℤ}

/-- If `Sq^i` raises degrees in `M` by `i`, it does so in the Singer construction. -/
theorem steenrodSq_smul_mem_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) (s : ℕ)
    {v : SingerModule M} (hv : v ∈ grading ℳ d) : steenrodSq s • v ∈ grading ℳ (d + s) := by
  rw [mem_grading_iff] at hv ⊢
  intro t
  rw [coeff_steenrodSq_smul]
  refine sum_mem fun j _ ↦ zsmul_mem ?_ _
  have h := hℳ j _ _ (hv (t - s + j))
  rwa [show d - 1 - (t - s + j) + j = d + s - 1 - t by ring] at h

/-- If `Sq^i` raises degrees in `M` by `i`, the augmentation preserves degrees. -/
theorem augmentation_mem_of_mem_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i))
    {v : SingerModule M} (hv : v ∈ grading ℳ d) : augmentation v ∈ ℳ d := by
  rw [mem_grading_iff] at hv
  rw [← sum_single_coeff v, map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [augmentation_single]
  split_ifs with hr
  · have h := hℳ (r + 1).toNat _ _ (hv r)
    rwa [Int.toNat_of_nonneg (by lia), show d - 1 - r + (r + 1) = d by ring] at h
  · exact zero_mem _

/-- If `Sq^i` raises degrees in `M` by `i`, the augmentation maps the elements of degree `d` of the
Singer construction onto those of `M`. -/
theorem map_augmentation_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) (d : ℤ) :
    (grading ℳ d).map (augmentation (M := M)).toAddMonoidHom = ℳ d := by
  refine le_antisymm ?_ fun a ha ↦ ⟨single (-1) a, by simpa using ha, by simp⟩
  rintro _ ⟨v, hv, rfl⟩
  exact augmentation_mem_of_mem_grading hℳ hv

/-- The map induced by a degree-preserving linear map preserves degrees. -/
theorem map_mem_grading {𝒩 : ℤ → AddSubgroup N} {f : M →ₗ[ModTwoSteenrodAlgebra] N}
    (hf : ∀ e, ∀ a ∈ ℳ e, f a ∈ 𝒩 e) {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    map f v ∈ grading 𝒩 d := by
  rw [coe_map]
  exact mapAddHom_mem_grading hf hv

end Grading

end ModTwo

end SingerModule

end TauCeti
