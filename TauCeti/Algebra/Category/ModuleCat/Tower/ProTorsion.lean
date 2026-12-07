/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero

/-!
# `lim` and `lim¹` of pro-torsion towers

A tower `A₀ ← A₁ ← ⋯` of modules over a commutative ring `R` is *pro-`r`-torsion*
(`CategoryTheory.Functor.IsProTorsionBy`) if for every `n` some composite transition `Aₘ → Aₙ` is
killed by `r`. This is weaker than `r` killing every term, and weaker than the tower being
pro-zero, but it is enough for `r` to kill `lim A` and `lim¹ A`: multiplication by `r` on the tower
factors through its image, a pro-zero tower, and pro-zero towers have vanishing `lim` and `lim¹`.

Consequently, in a levelwise exact sequence of towers `K → A → B → C` whose error terms `K` and
`C` are pro-`s`-torsion and pro-`r`-torsion, the map `lim A → lim B` has kernel killed by `r` and
cokernel killed by `s * r`, and the map `lim¹ A → lim¹ B` has kernel killed by `s * r`. If moreover
`B → C` is levelwise surjective, that is the sequence is `K → A → B → C → 0`, then the cokernel of
`lim¹ A → lim¹ B` is killed by `r`. This is the form in which almost-pro-zero towers
(`TauCeti.Almost.BasicSetup.IsAlmostProZero`) are invisible to `lim` and `lim¹` up to almost zero
modules.

## Main declarations

* `TauCeti.ModuleTower.isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero`: a tower is
  pro-`r`-torsion iff `r` kills, for every `n`, some composite transition `transitionOfLE` into
  `Aₙ`.
* `TauCeti.ModuleTower.isTorsionBy_lim_of_isProTorsionBy`,
  `TauCeti.ModuleTower.isTorsionBy_limOne_of_isProTorsionBy`: `r` kills `lim A` and `lim¹ A` for a
  pro-`r`-torsion tower `A`.
* `TauCeti.ModuleTower.smul_eq_zero_of_limMap_eq_zero`,
  `TauCeti.ModuleTower.smul_mem_range_limMap`,
  `TauCeti.ModuleTower.smul_eq_zero_of_limOneMap_eq_zero`: annihilators of the kernel and cokernel
  of `lim A → lim B` and of the kernel of `lim¹ A → lim¹ B` in a levelwise exact sequence
  `K → A → B → C` with pro-torsion error terms.
* `TauCeti.ModuleTower.smul_mem_range_limOneMap`: the annihilator of the cokernel of
  `lim¹ A → lim¹ B` in a levelwise exact sequence `A → B → C → 0` with pro-torsion `C`.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  §3, Lemma 3.4.
* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [CommRing R] {F : ModuleTower.{v} R} {r s : R}

/-- A tower of modules is pro-`r`-torsion exactly when `r` kills, for every `n`, some composite
transition `Aₘ → Aₙ`. -/
theorem isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero :
    F.IsProTorsionBy r ↔ ∀ n, ∃ (m : ℕ) (h : n ≤ m), r • F.transitionOfLE h = 0 := by
  rw [Functor.isProTorsionBy_iff_forall_exists_le]
  simp only [ModuleCat.hom_ext_iff, ModuleCat.hom_smul, ModuleCat.hom_zero, transitionOfLE_def]

/-- **`r` kills the limit of a pro-`r`-torsion tower.** -/
theorem isTorsionBy_lim_of_isProTorsionBy (hF : F.IsProTorsionBy r) :
    Module.IsTorsionBy R F.lim r := fun x ↦ by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, h, hm⟩ := isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero.mp hF n
  simpa [F.transitionOfLE_coe_lim x h] using LinearMap.congr_fun hm ((x : F.Product) m)

/-- **`r` kills the first derived limit of a pro-`r`-torsion tower.** -/
theorem isTorsionBy_limOne_of_isProTorsionBy (hF : F.IsProTorsionBy r) :
    Module.IsTorsionBy R F.limOne r := fun x ↦ by
  -- The coimage of `r • 𝟙 F` is the cokernel of the inclusion of the `r`-torsion subtower, which
  -- is pro-zero because that inclusion is a pro-isomorphism.
  have hQ : (Abelian.coimage (r • 𝟙 F)).IsProZero :=
    ((Functor.proIsomorphisms_kernel_ι_smul_id_iff r F).mpr hF).2
  have h := LinearMap.congr_fun (limOneMap_comp_eq_zero_of_isProZero
    (Abelian.coimage.π (r • 𝟙 F)) (Abelian.factorThruCoimage (r • 𝟙 F)) hQ) x
  rwa [Abelian.coimage.fac, limOneMap_smul, limOneMap_id, LinearMap.smul_apply,
    LinearMap.id_apply] at h

/-- In a pro-`r`-torsion tower, `r` times any family of the product of the terms lies in the image
of the shift map. This is `isTorsionBy_limOne_of_isProTorsionBy` before passing to the quotient
`lim¹ A`. -/
theorem smul_mem_range_shift_of_isProTorsionBy (hF : F.IsProTorsionBy r) (x : F.Product) :
    r • x ∈ LinearMap.range F.shift :=
  (Submodule.Quotient.mk_eq_zero _).mp
    (isTorsionBy_limOne_of_isProTorsionBy hF (x := Submodule.Quotient.mk x))

section Exact

variable {K G C : ModuleTower.{v} R} {i : K ⟶ F} {f : F ⟶ G} {g : G ⟶ C}

/-- In a levelwise exact sequence `A → B → C` with `C` pro-`r`-torsion, if the image in `C` of a
family `z` of `B` is compatible, then `r • z` is the image of a family of `A`. -/
theorem exists_productMap_eq_smul_of_isProTorsionBy
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom) (hC : C.IsProTorsionBy r)
    {z : G.Product} (hz : productMap g z ∈ C.lim) : ∃ w, productMap f w = r • z :=
  (exact_productMap hfg _).mp <| by
    rw [map_smul]
    exact congrArg Subtype.val (isTorsionBy_lim_of_isProTorsionBy hC (x := ⟨_, hz⟩))

/-- In a levelwise exact sequence `K → A → B`, a pro-`r`-torsion tower `K` makes the kernel of
`lim A → lim B` killed by `r`. -/
theorem smul_eq_zero_of_limMap_eq_zero
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom) (hK : K.IsProTorsionBy r)
    {x : F.lim} (hx : limMap f x = 0) : r • x = 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, h, hm⟩ := isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero.mp hK n
  -- The component of `x` at level `m` comes from `K`, whose transition to level `n` `r` kills.
  obtain ⟨k, hk⟩ := (hif m _).mp (by
    simpa using congrArg (fun y : G.lim ↦ (y : G.Product) m) hx)
  have hn : (i.app (op n)).hom (K.transitionOfLE h k) = (x : F.Product) n := by
    rw [← LinearMap.comp_apply, app_comp_transitionOfLE, LinearMap.comp_apply, hk,
      F.transitionOfLE_coe_lim x h]
  simpa [hn] using congrArg (i.app (op n)).hom (LinearMap.congr_fun hm k)

/-- In a levelwise exact sequence `K → A → B → C` with `K` pro-`s`-torsion and `C`
pro-`r`-torsion, every element of `lim B` multiplied by `s * r` comes from `lim A`. -/
theorem smul_mem_range_limMap
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : K.IsProTorsionBy s) (hC : C.IsProTorsionBy r) (y : G.lim) :
    (s * r) • y ∈ LinearMap.range (limMap f) := by
  -- Since `r` kills `lim C`, the family `r • y` lifts levelwise to a family `x` of `A`.
  obtain ⟨x, hx⟩ : ∃ x, productMap f x = r • (y : G.Product) :=
    exists_productMap_eq_smul_of_isProTorsionBy hfg hC
      (coe_limMap_apply g y ▸ (limMap g y).property)
  -- The shift of `x` comes from a family `k` of `K`.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = F.shift x := (exact_productMap hif _).mp (by
    rw [← shift_natural_apply, hx, map_smul, LinearMap.mem_ker.mp (G.lim_eq_ker ▸ y.property),
      smul_zero])
  -- Since `s` kills `lim¹ K`, the family `s • k` is a shift, and correcting `s • x` by its
  -- preimage gives a compatible family.
  obtain ⟨κ, hκ⟩ := smul_mem_range_shift_of_isProTorsionBy hK k
  have hmem : s • x - productMap i κ ∈ F.lim := by
    rw [lim_eq_ker, LinearMap.mem_ker, map_sub, map_smul, shift_natural_apply, hκ, ← hk,
      map_smul, sub_self]
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [coe_limMap_apply, hx, smul_smul, (exact_productMap hif).apply_apply_eq_zero]

/-- In a levelwise exact sequence `K → A → B → C` with `K` pro-`s`-torsion and `C`
pro-`r`-torsion, the kernel of `lim¹ A → lim¹ B` is killed by `s * r`. -/
theorem smul_eq_zero_of_limOneMap_eq_zero
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : K.IsProTorsionBy s) (hC : C.IsProTorsionBy r) {x : F.limOne}
    (hx : limOneMap f x = 0) : (s * r) • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [limOneMap_mk, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨z, hz⟩ := hx
  -- The image of `z` in `C` is a compatible family, so `r` kills it and `r • z` lifts to `A`.
  have hgz : productMap g z ∈ C.lim := by
    rw [lim_eq_ker, LinearMap.mem_ker, shift_natural_apply, hz,
      (exact_productMap hfg).apply_apply_eq_zero]
  obtain ⟨w, hw⟩ := exists_productMap_eq_smul_of_isProTorsionBy hfg hC hgz
  -- Then `r • x - shift w` comes from a family `k` of `K`, and `s • k` is a shift.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = r • x - F.shift w := (exact_productMap hif _).mp (by
    rw [map_sub, map_smul, ← shift_natural_apply, hw, map_smul, hz, sub_self])
  obtain ⟨κ, hκ⟩ := smul_mem_range_shift_of_isProTorsionBy hK k
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨s • w + productMap i κ, ?_⟩
  simp [shift_natural_apply, hκ, hk, smul_sub, smul_smul]

/-- In a levelwise exact sequence `A → B → C → 0` with `C` pro-`r`-torsion, every element of
`lim¹ B` multiplied by `r` comes from `lim¹ A`. -/
theorem smul_mem_range_limOneMap
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) (hC : C.IsProTorsionBy r)
    (y : G.limOne) : r • y ∈ LinearMap.range (limOneMap f) :=
  (exact_limOneMap hfg hg _).mp (by
    rw [map_smul, isTorsionBy_limOne_of_isProTorsionBy hC])

end Exact

end TauCeti.ModuleTower
