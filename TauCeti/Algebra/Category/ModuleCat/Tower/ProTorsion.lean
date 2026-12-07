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
`C` are pro-`s`-torsion and pro-`r`-torsion, the maps `lim A → lim B` and `lim¹ A → lim¹ B` have
kernel and cokernel killed by `s * r`. This is the form in which almost-pro-zero towers
(`TauCeti.Almost.BasicSetup.IsAlmostProZero`) are invisible to `lim` and `lim¹` up to almost zero
modules.

## Main declarations

* `TauCeti.ModuleTower.limMap_comp_eq_zero_of_isProZero`,
  `TauCeti.ModuleTower.limOneMap_comp_eq_zero_of_isProZero`: a morphism of towers factoring
  through a pro-zero tower induces zero on `lim` and on `lim¹`.
* `TauCeti.ModuleTower.isProTorsionBy_iff_exists_smul_transitionOfLE_eq_zero`: a tower is
  pro-`r`-torsion iff `r` kills, for every `n`, some composite transition `transitionOfLE` into
  `Aₙ`.
* `TauCeti.ModuleTower.isTorsionBy_lim_of_isProTorsionBy`,
  `TauCeti.ModuleTower.isTorsionBy_limOne_of_isProTorsionBy`: `r` kills `lim A` and `lim¹ A` for a
  pro-`r`-torsion tower `A`.
* `TauCeti.ModuleTower.smul_eq_zero_of_limMap_eq_zero`,
  `TauCeti.ModuleTower.smul_mem_range_limMap`,
  `TauCeti.ModuleTower.smul_eq_zero_of_limOneMap_eq_zero`,
  `TauCeti.ModuleTower.smul_mem_range_limOneMap`: annihilators of the kernels and cokernels of
  `lim A → lim B` and `lim¹ A → lim¹ B` in a levelwise exact sequence `K → A → B → C` with
  pro-torsion error terms.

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

section Ring

variable {R : Type u} [Ring R] {F G Q : ModuleTower.{v} R}

/-- A morphism of towers that factors through a pro-zero tower induces zero on inverse limits. -/
theorem limMap_comp_eq_zero_of_isProZero (π : F ⟶ Q) (ι : Q ⟶ G) (hQ : Q.IsProZero) :
    limMap (π ≫ ι) = 0 := by
  have : Subsingleton Q.lim := Submodule.subsingleton_iff_eq_bot.mpr (lim_eq_bot_of_isProZero hQ)
  refine LinearMap.ext fun x ↦ ?_
  rw [limMap_comp, LinearMap.comp_apply, Subsingleton.elim (limMap π x) 0, map_zero,
    LinearMap.zero_apply]

/-- A morphism of towers that factors through a pro-zero tower induces zero on first derived
limits. -/
theorem limOneMap_comp_eq_zero_of_isProZero (π : F ⟶ Q) (ι : Q ⟶ G) (hQ : Q.IsProZero) :
    limOneMap (π ≫ ι) = 0 := by
  have := subsingleton_limOne_of_isProZero hQ
  refine LinearMap.ext fun x ↦ ?_
  rw [limOneMap_comp, LinearMap.comp_apply, Subsingleton.elim (limOneMap π x) 0, map_zero,
    LinearMap.zero_apply]

end Ring

section CommRing

variable {R : Type u} [CommRing R] {F G : ModuleTower.{v} R}

/-- The map on products induced by `r • f` is `r` times the map induced by `f`. -/
@[simp]
theorem productMap_smul (r : R) (f : F ⟶ G) : productMap (r • f) = r • productMap f := by
  ext x n
  simp

/-- The map on limits induced by `r • f` is `r` times the map induced by `f`. -/
@[simp]
theorem limMap_smul (r : R) (f : F ⟶ G) : limMap (r • f) = r • limMap f :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [coe_limMap_apply]

/-- The map on first derived limits induced by `r • f` is `r` times the map induced by `f`. -/
@[simp]
theorem limOneMap_smul (r : R) (f : F ⟶ G) : limOneMap (r • f) = r • limOneMap f := by
  ext x
  simp [← Submodule.Quotient.mk_smul]

variable {r s : R}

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
  rw [Submodule.coe_smul, Pi.smul_apply, ← F.transitionOfLE_coe_lim x h, ← LinearMap.smul_apply,
    hm, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]

/-- **`r` kills the first derived limit of a pro-`r`-torsion tower.** Multiplication by `r` on the
tower factors through its coimage, which is pro-zero. -/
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

section Exact

variable {K F G C : ModuleTower.{v} R} {i : K ⟶ F} {f : F ⟶ G} {g : G ⟶ C}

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
  rw [Submodule.coe_smul, Pi.smul_apply, ← F.transitionOfLE_coe_lim x h, ← hk,
    ← LinearMap.comp_apply, ← app_comp_transitionOfLE, LinearMap.comp_apply, ← map_smul,
    ← LinearMap.smul_apply, hm, LinearMap.zero_apply, map_zero, Submodule.coe_zero,
    Pi.zero_apply]

/-- In a levelwise exact sequence `K → A → B → C` with `K` pro-`s`-torsion and `C`
pro-`r`-torsion, every element of `lim B` multiplied by `s * r` comes from `lim A`. -/
theorem smul_mem_range_limMap
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : K.IsProTorsionBy s) (hC : C.IsProTorsionBy r) (y : G.lim) :
    (s * r) • y ∈ LinearMap.range (limMap f) := by
  -- Since `r` kills `lim C`, the family `r • y` lifts levelwise to a family `x` of `A`.
  obtain ⟨x, hx⟩ : ∃ x, productMap f x = r • (y : G.Product) := (exact_productMap hfg _).mp (by
    simpa using congrArg Subtype.val (isTorsionBy_lim_of_isProTorsionBy hC (x := limMap g y)))
  -- The shift of `x` comes from a family `k` of `K`.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = F.shift x := (exact_productMap hif _).mp (by
    rw [← shift_natural_apply, hx, map_smul, LinearMap.mem_ker.mp (G.lim_eq_ker ▸ y.property),
      smul_zero])
  -- Since `s` kills `lim¹ K`, the family `s • k` is a shift, and correcting `s • x` by its
  -- preimage gives a compatible family.
  obtain ⟨κ, hκ⟩ : s • k ∈ LinearMap.range K.shift :=
    (Submodule.Quotient.mk_eq_zero _).mp (isTorsionBy_limOne_of_isProTorsionBy hK
      (x := Submodule.Quotient.mk k))
  have hmem : s • x - productMap i κ ∈ F.lim := by
    rw [lim_eq_ker, LinearMap.mem_ker, map_sub, map_smul, shift_natural_apply, hκ, ← hk,
      map_smul, sub_self]
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  rw [coe_limMap_apply, map_sub, map_smul, hx, ← productMap_comp_apply,
    comp_eq_zero_of_exact hif, productMap_zero, LinearMap.zero_apply, sub_zero, smul_smul,
    Submodule.coe_smul]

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
    rw [lim_eq_ker, LinearMap.mem_ker, shift_natural_apply, hz, ← productMap_comp_apply,
      comp_eq_zero_of_exact hfg, productMap_zero, LinearMap.zero_apply]
  obtain ⟨w, hw⟩ : ∃ w, productMap f w = r • z := (exact_productMap hfg _).mp (by
    simpa using congrArg Subtype.val (isTorsionBy_lim_of_isProTorsionBy hC (x := ⟨_, hgz⟩)))
  -- Then `r • x - shift w` comes from a family `k` of `K`, and `s • k` is a shift.
  obtain ⟨k, hk⟩ : ∃ k, productMap i k = r • x - F.shift w := (exact_productMap hif _).mp (by
    rw [map_sub, map_smul, ← shift_natural_apply, hw, map_smul, hz, sub_self])
  obtain ⟨κ, hκ⟩ : s • k ∈ LinearMap.range K.shift :=
    (Submodule.Quotient.mk_eq_zero _).mp (isTorsionBy_limOne_of_isProTorsionBy hK
      (x := Submodule.Quotient.mk k))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨s • w + productMap i κ, ?_⟩
  rw [map_add, map_smul, shift_natural_apply, hκ, map_smul, hk, smul_sub, add_sub_cancel,
    smul_smul]

/-- In a levelwise exact sequence `A → B → C → 0` with `C` pro-`r`-torsion, every element of
`lim¹ B` multiplied by `r` comes from `lim¹ A`. -/
theorem smul_mem_range_limOneMap
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) (hC : C.IsProTorsionBy r)
    (y : G.limOne) : r • y ∈ LinearMap.range (limOneMap f) :=
  (exact_limOneMap hfg hg _).mp (by
    rw [map_smul, isTorsionBy_limOne_of_isProTorsionBy hC])

end Exact

end CommRing

end TauCeti.ModuleTower
