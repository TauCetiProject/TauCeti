/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Order.PartialSups
import TauCeti.CategoryTheory.Functor.InverseSystem
import TauCeti.CategoryTheory.Limits.IsLimit
import TauCeti.CategoryTheory.Preadditive.Tower.Difference

/-!
# `lim` and `lim¹` of towers of modules

A *tower* of modules over a ring `R` is a functor `ℕᵒᵖ ⥤ ModuleCat R`, that is, a sequence of
modules `A₀ ← A₁ ← A₂ ← ⋯` with transition maps `φₙ : Aₙ₊₁ → Aₙ`. On the product `∏ₙ Aₙ` the
*shift* `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)` is `R`-linear; its kernel `lim A` is the module of compatible
families and its cokernel is `lim¹ A`. This file shows that `lim A`, with its projections, is a
limit of the tower in `ModuleCat R`, that `lim¹ A` vanishes if and only if the shift is surjective,
and hence that `lim¹ A` vanishes when every transition map is surjective. By Stacks, Tag 07KW,
`lim` and `lim¹` are the derived functors `R⁰lim` and `R¹lim` on `ℕ`-indexed towers, whose higher
derived limits vanish; that identification is not formalized here.
The shift presentation is the input to the six-term sequence of a short exact sequence of towers,
to Milnor sequences for towers of complexes, and to derived limits of towers of modules.

The ring `R` is only assumed associative and unital, so towers of left modules over a
noncommutative ring are allowed.

## Main declarations

* `TauCeti.ModuleTower`: towers of `R`-modules, the functor category `ℕᵒᵖ ⥤ ModuleCat R`.
* `TauCeti.ModuleTower.transitionOfLE`: the composite transition maps `Aₖ → Aₙ`, `n ≤ k`.
* `TauCeti.ModuleTower.shift`: the shift map `δ` on the product of the terms.
* `TauCeti.ModuleTower.lim`, `TauCeti.ModuleTower.limOne`: its kernel and cokernel.
* `TauCeti.ModuleTower.mem_lim`: `lim` consists of the families compatible with the transitions.
* `TauCeti.ModuleTower.isLimitLimCone`: `lim`, with its projections, is a limit of the tower.
* `TauCeti.ModuleTower.limLift_bijective`: a compatible family of maps into the terms that is
  injective at some index and cofinally surjective induces a bijection onto `lim`.
* `TauCeti.ModuleTower.exists_limπ_eq_of_forall_exists_transition_eq`: an element that lifts step
  by step along the transitions from its index on, through elements with a given property, lifts to
  `lim A`.
* `TauCeti.ModuleTower.limπ_injective_of_le`, `TauCeti.ModuleTower.limπ_surjective_of_le`,
  `TauCeti.ModuleTower.limπ_surjective`, `TauCeti.ModuleTower.limπ_bijective_of_le`: if the
  transitions from index `n` on are injective (surjective, bijective), so is the projection
  `lim A → Aₙ`.
* `TauCeti.ModuleTower.limMap`, `TauCeti.ModuleTower.limOneMap`: the linear maps induced by a
  morphism of towers, with their identity, composition, zero and addition laws, and, over a
  commutative ring, their compatibility with scalar multiplication
  (`TauCeti.ModuleTower.limMap_smul`, `TauCeti.ModuleTower.limOneMap_smul`).
* `TauCeti.ModuleTower.limEquivOfIso`, `TauCeti.ModuleTower.limOneEquivOfIso`: the linear
  equivalences on `lim` and `lim¹` induced by an isomorphism of towers.
* `TauCeti.ModuleTower.limMap_inj`: a morphism out of a tower with surjective transitions is
  determined by the map it induces on `lim`.
* `TauCeti.ModuleTower.limMap_injective_of_cofinal`, `TauCeti.ModuleTower.limMap_injective`,
  `TauCeti.ModuleTower.limOneMap_surjective_of_cofinal`,
  `TauCeti.ModuleTower.limOneMap_surjective`: morphisms that are injective (surjective) at
  arbitrarily large indices induce injective (surjective) maps on `lim` (`lim¹`).
* `TauCeti.ModuleTower.subsingleton_limOne_iff`: `lim¹` vanishes if and only if the shift map is
  surjective.
* `TauCeti.ModuleTower.mem_range_shift_of_eq_zero_of_le`: every eventually zero family lies in the
  image of the shift map.
* `TauCeti.ModuleTower.mem_range_shift_of_le_map`: a family of submodules with `Bₙ ⊆ φₙ(Bₙ₊₁)`
  from some index `N` on has every family with `cₙ ∈ Bₙ` for `n ≥ N` in the image of the shift map.
* `TauCeti.ModuleTower.exists_sub_shift_mem`: if every `Bₙ ⊆ Aₙ` contains the image of some
  composite transition into `Aₙ`, then every family lies in `∏ₙ Bₙ` modulo the image of the shift
  map.
* `TauCeti.ModuleTower.shift_surjective_of_le`,
  `TauCeti.ModuleTower.subsingleton_limOne_of_surjective_of_le`,
  `TauCeti.ModuleTower.subsingleton_limOne_of_surjective`: towers with eventually surjective
  transitions have surjective shift map and vanishing `lim¹`.
* `TauCeti.ModuleTower.subsingleton_limOne_of_add_eq_id`: a tower which is a direct sum of two
  towers with vanishing `lim¹` has vanishing `lim¹`.
* `TauCeti.ModuleTower.constToLim`: the bijection from `M` to the limit of the constant tower on
  `M`, whose `lim¹` vanishes (`TauCeti.ModuleTower.subsingleton_limOne_const`).
* `TauCeti.ModuleTower.smulTower`: the tower `M ←f M ←f ⋯` of a module over a commutative ring,
  whose transitions are multiplication by `f`.

## References

* [Stacks: More on Algebra, Lemma 15.88.1, Tag 07KW](https://stacks.math.columbia.edu/tag/07KW)
* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Opposite

universe v u

/-- A tower of `R`-modules: a functor `ℕᵒᵖ ⥤ ModuleCat R`, given by modules `Aₙ` and transition
maps `Aₙ₊₁ → Aₙ`. Morphisms of towers are natural transformations. -/
abbrev ModuleTower (R : Type u) [Ring R] := ℕᵒᵖ ⥤ ModuleCat.{v} R

namespace ModuleTower

section Ring

variable {R : Type u} [Ring R]

section Basic

variable (F : ModuleTower.{v} R)

/-- The product `∏ₙ Aₙ` of the terms of a tower. -/
abbrev Product := ∀ n : ℕ, F.obj (op n)

/-- The transition map `Aₙ₊₁ → Aₙ` of a tower. -/
def transition (n : ℕ) : F.obj (op (n + 1)) →ₗ[R] F.obj (op n) :=
  (F.map (homOfLE (Nat.le_succ n)).op).hom

theorem transition_def (n : ℕ) : F.transition n = (F.map (homOfLE (Nat.le_succ n)).op).hom :=
  (rfl)

/-- The composite transition map `Aₖ → Aₙ` of a tower, for `n ≤ k`. -/
def transitionOfLE {n k : ℕ} (h : n ≤ k) : F.obj (op k) →ₗ[R] F.obj (op n) :=
  (F.map (homOfLE h).op).hom

theorem transitionOfLE_def {n k : ℕ} (h : n ≤ k) :
    F.transitionOfLE h = (F.map (homOfLE h).op).hom :=
  (rfl)

/-- Every map `F.map f : Aₖ → Aₙ` of a tower is the composite transition `transitionOfLE`. -/
@[simp]
theorem map_hom_eq_transitionOfLE {n k : ℕ} (f : op k ⟶ op n) :
    (F.map f).hom = F.transitionOfLE (leOfHom f.unop) := by
  rw [transitionOfLE_def, Subsingleton.elim (homOfLE _).op f]

@[simp]
theorem transitionOfLE_succ (n : ℕ) : F.transitionOfLE (Nat.le_succ n) = F.transition n :=
  (rfl)

@[simp]
theorem transitionOfLE_refl (n : ℕ) : F.transitionOfLE (le_refl n) = LinearMap.id := by
  simp [transitionOfLE_def]

@[simp]
theorem transitionOfLE_comp_transitionOfLE {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    F.transitionOfLE hmn ∘ₗ F.transitionOfLE hnk = F.transitionOfLE (hmn.trans hnk) := by
  simp only [transitionOfLE_def, ← ModuleCat.hom_comp, ← F.map_comp, ← op_comp, homOfLE_comp]

@[simp]
theorem transitionOfLE_transitionOfLE {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k)
    (x : F.obj (op k)) :
    F.transitionOfLE hmn (F.transitionOfLE hnk x) = F.transitionOfLE (hmn.trans hnk) x :=
  LinearMap.congr_fun (F.transitionOfLE_comp_transitionOfLE hmn hnk) x

@[simp]
theorem transition_transitionOfLE {n k : ℕ} (h : n + 1 ≤ k) (x : F.obj (op k)) :
    F.transition n (F.transitionOfLE h x) = F.transitionOfLE ((Nat.le_succ n).trans h) x :=
  F.transitionOfLE_transitionOfLE (Nat.le_succ n) h x

@[simp]
theorem transitionOfLE_transition {n k : ℕ} (h : n ≤ k) (x : F.obj (op (k + 1))) :
    F.transitionOfLE h (F.transition k x) = F.transitionOfLE (h.trans (Nat.le_succ k)) x :=
  F.transitionOfLE_transitionOfLE h (Nat.le_succ k) x

/-- The images of the composite transitions into a fixed term `Aₙ` decrease as the source
index grows. -/
theorem range_transitionOfLE_le {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    LinearMap.range (F.transitionOfLE (hmn.trans hnk)) ≤
      LinearMap.range (F.transitionOfLE hmn) := by
  rw [← F.transitionOfLE_comp_transitionOfLE hmn hnk]
  exact LinearMap.range_comp_le_range _ _

/-- If every transition map `F.transition n` with `m ≤ n < k` is surjective, then so is the
composite transition `Aₖ → Aₘ`. -/
theorem transitionOfLE_surjective {m k : ℕ}
    (h : ∀ n, m ≤ n → n < k → Function.Surjective (F.transition n))
    (hmk : m ≤ k) : Function.Surjective (F.transitionOfLE hmk) := by
  simp only [transition_def, transitionOfLE_def, ← ModuleCat.epi_iff_surjective] at h ⊢
  exact Functor.map_homOfLE_op_mem (MorphismProperty.epimorphisms _) hmk h

/-- The shift map `δ : ∏ₙ Aₙ → ∏ₙ Aₙ`, `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)`. -/
def shift : F.Product →ₗ[R] F.Product :=
  LinearMap.id - LinearMap.pi fun n ↦ F.transition n ∘ₗ LinearMap.proj (n + 1)

@[simp]
theorem shift_apply (x : F.Product) (n : ℕ) :
    F.shift x n = x n - F.transition n (x (n + 1)) :=
  (rfl)

/-- The limit `lim A` of a tower, the kernel of the shift map: the families `(xₙ)` with
`φₙ(xₙ₊₁) = xₙ` for every `n`. -/
def lim : Submodule R F.Product :=
  LinearMap.ker F.shift

/-- The first derived limit `lim¹ A` of a tower, the cokernel of the shift map. -/
abbrev limOne : Type _ :=
  F.Product ⧸ LinearMap.range F.shift

theorem lim_eq_ker : F.lim = LinearMap.ker F.shift :=
  (rfl)

/-- `x ∈ lim A` if and only if `φₙ(xₙ₊₁) = xₙ` for every `n`: `lim A` is exactly the module of
compatible families. -/
@[simp]
theorem mem_lim {x : F.Product} : x ∈ F.lim ↔ ∀ n, F.transition n (x (n + 1)) = x n := by
  rw [lim_eq_ker, LinearMap.mem_ker, funext_iff]
  simp only [shift_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun n ↦ eq_comm

/-- The projection `lim A → Aₙ`. -/
def limπ (n : ℕ) : F.lim →ₗ[R] F.obj (op n) :=
  LinearMap.proj n ∘ₗ F.lim.subtype

@[simp]
theorem limπ_apply (n : ℕ) (x : F.lim) : F.limπ n x = (x : F.Product) n :=
  (rfl)

/-- Two points of `lim A` are equal when all their coordinates agree. -/
@[ext]
theorem lim_ext {x y : F.lim} (h : ∀ n, F.limπ n x = F.limπ n y) : x = y :=
  Subtype.ext <| funext h

/-- An element of `lim A` is compatible with the transition `Aₙ₊₁ → Aₙ`. -/
@[simp]
theorem transition_coe_lim_succ (x : F.lim) (n : ℕ) :
    F.transition n ((x : F.Product) (n + 1)) = (x : F.Product) n :=
  F.mem_lim.1 x.property n

@[simp]
theorem transition_comp_limπ (n : ℕ) : F.transition n ∘ₗ F.limπ (n + 1) = F.limπ n := by
  ext x
  exact F.mem_lim.1 x.property n

@[ext]
theorem lim_hom_ext {P : Type*} [AddCommMonoid P] [Module R P] {f g : P →ₗ[R] F.lim}
    (h : ∀ n, F.limπ n ∘ₗ f = F.limπ n ∘ₗ g) : f = g := by
  ext p n
  exact LinearMap.congr_fun (h n) p

/-- The universal property of `lim A`: a family of linear maps `P → Aₙ` compatible with the
transitions factors through `lim A`. -/
def limLift {P : Type*} [AddCommMonoid P] [Module R P] (f : ∀ n, P →ₗ[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ f (n + 1) = f n) : P →ₗ[R] F.lim :=
  LinearMap.codRestrict F.lim (LinearMap.pi f) fun p ↦
    F.mem_lim.2 fun n ↦ LinearMap.congr_fun (hf n) p

@[simp]
theorem coe_limLift_apply {P : Type*} [AddCommMonoid P] [Module R P]
    (f : ∀ n, P →ₗ[R] F.obj (op n)) (hf : ∀ n, F.transition n ∘ₗ f (n + 1) = f n) (p : P)
    (n : ℕ) : (F.limLift f hf p : F.Product) n = f n p :=
  (rfl)

@[simp]
theorem limπ_comp_limLift {P : Type*} [AddCommMonoid P] [Module R P]
    (f : ∀ n, P →ₗ[R] F.obj (op n)) (hf : ∀ n, F.transition n ∘ₗ f (n + 1) = f n) (n : ℕ) :
    F.limπ n ∘ₗ F.limLift f hf = f n :=
  (rfl)

/-- The kernel of the map `P → lim A` induced by a compatible family of maps `fₙ : P → Aₙ` is the
intersection of the kernels of the `fₙ`. -/
@[simp]
theorem ker_limLift {P : Type*} [AddCommMonoid P] [Module R P]
    (f : ∀ n, P →ₗ[R] F.obj (op n)) (hf : ∀ n, F.transition n ∘ₗ f (n + 1) = f n) :
    LinearMap.ker (F.limLift f hf) = ⨅ n, LinearMap.ker (f n) := by
  rw [limLift, LinearMap.ker_codRestrict, LinearMap.ker_pi]

/-- The cone over a tower with vertex `lim A` and the projections `lim A → Aₙ`. -/
@[expose]
def limCone : Limits.Cone F where
  pt := ModuleCat.of R F.lim
  π := NatTrans.ofOpSequence (fun n ↦ ModuleCat.ofHom (F.limπ n)) fun n ↦ by
    ext x
    exact (F.mem_lim.1 x.property n).symm

@[simp]
theorem limCone_pt : F.limCone.pt = ModuleCat.of R F.lim :=
  (rfl)

@[simp]
theorem limCone_π_app (n : ℕ) : (F.limCone.π.app (op n)).hom = F.limπ n :=
  (rfl)

/-- An element of `lim A` is compatible with every composite transition `Aₙ → Aₘ`, `m ≤ n`. -/
theorem map_apply_of_mem_lim {x : F.Product} (hx : x ∈ F.lim) {m n : ℕ} (f : op n ⟶ op m) :
    (F.map f).hom (x n) = x m :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.limCone.π.naturality f)) ⟨x, hx⟩).symm

/-- An element of `lim A` is compatible with the composite transition `Aₖ → Aₙ`, `n ≤ k`. -/
theorem transitionOfLE_apply_of_mem_lim {x : F.Product} (hx : x ∈ F.lim) {n k : ℕ}
    (h : n ≤ k) : F.transitionOfLE h (x k) = x n :=
  F.map_apply_of_mem_lim hx (homOfLE h).op

/-- An element of `lim A` is compatible with the composite transition `Aₖ → Aₙ`, `n ≤ k`. -/
@[simp]
theorem transitionOfLE_coe_lim (x : F.lim) {n k : ℕ} (h : n ≤ k) :
    F.transitionOfLE h ((x : F.Product) k) = (x : F.Product) n :=
  F.transitionOfLE_apply_of_mem_lim x.property h

@[simp]
theorem transitionOfLE_comp_limπ {n k : ℕ} (h : n ≤ k) :
    F.transitionOfLE h ∘ₗ F.limπ k = F.limπ n := by
  ext x
  exact F.transitionOfLE_coe_lim x h

/-- The kernels of the projections `lim A → Aₙ` decrease as `n` grows. -/
theorem ker_limπ_antitone : Antitone fun n ↦ LinearMap.ker (F.limπ n) := fun n k h x hx ↦ by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← F.transitionOfLE_comp_limπ h, LinearMap.comp_apply, hx, map_zero]

/-- If a compatible family of linear maps `fₙ : P → Aₙ` is injective at some index `N` and
surjective at arbitrarily large indices, then the induced map `P → lim A` is bijective. -/
theorem limLift_bijective {P : Type*} [AddCommMonoid P] [Module R P]
    (f : ∀ n, P →ₗ[R] F.obj (op n)) (hf : ∀ n, F.transition n ∘ₗ f (n + 1) = f n) {N : ℕ}
    (hinj : Function.Injective (f N))
    (hsurj : ∀ m, ∃ n, m ≤ n ∧ Function.Surjective (f n)) :
    Function.Bijective (F.limLift f hf) := by
  -- The family is compatible with every composite transition.
  have hcomp {n k : ℕ} (hnk : n ≤ k) (p : P) : F.transitionOfLE hnk (f k p) = f n p :=
    F.transitionOfLE_coe_lim (F.limLift f hf p) hnk
  refine ⟨fun p q hpq ↦ hinj ?_, fun y ↦ ?_⟩
  · rw [← F.coe_limLift_apply f hf p N, ← F.coe_limLift_apply f hf q N, hpq]
  obtain ⟨n₀, hn₀, hsurj₀⟩ := hsurj N
  obtain ⟨p, hp⟩ := hsurj₀ ((y : F.Product) n₀)
  have hpN : f N p = (y : F.Product) N := by
    rw [← hcomp hn₀, hp, transitionOfLE_coe_lim]
  refine ⟨p, Subtype.ext <| funext fun n ↦ ?_⟩
  -- At an index `m ≥ max n N` where `f m` is surjective, the preimage of `yₘ` maps to `y_N`
  -- and hence equals `p`.
  obtain ⟨m, hm, hsurjm⟩ := hsurj (max n N)
  obtain ⟨q, hq⟩ := hsurjm ((y : F.Product) m)
  have hqp : q = p := hinj <| by
    rw [hpN, ← hcomp ((le_max_right n N).trans hm), hq, transitionOfLE_coe_lim]
  rw [coe_limLift_apply, ← hcomp ((le_max_left n N).trans hm), ← hqp, hq, transitionOfLE_coe_lim]

/-- `lim A`, with its projections, is a limit of the tower `A` in `ModuleCat R`. -/
def isLimitLimCone : Limits.IsLimit F.limCone where
  lift s := ModuleCat.ofHom <| F.limLift (fun n ↦ (s.π.app (op n)).hom) fun n ↦ by
    rw [transition_def, ← ModuleCat.hom_comp, s.w]
  fac s n := by
    ext x
    rfl
  uniq s g hg := by
    ext x : 2
    exact Subtype.ext <| funext fun n ↦
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hg (op n))) x

/-- `lim¹ A` vanishes if and only if the shift map is surjective. -/
theorem subsingleton_limOne_iff : Subsingleton F.limOne ↔ Function.Surjective F.shift := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

/-- The projection of the categorical product to `Aₙ`, evaluated at the element corresponding to a
family `b`, is `bₙ`. -/
private theorem piπ_piIsoPi_inv_apply (b : F.Product) (n : ℕ) :
    (Limits.Pi.π (fun n : ℕ ↦ F.obj (op n)) n).hom
      ((ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv.hom b) = b n :=
  -- the Mathlib lemma, with the coercions of morphisms to functions written as `ModuleCat.Hom.hom`
  ModuleCat.piIsoPi_inv_kernel_ι_apply _ n b

/-- Let `(Mₙ)` be a monotone sequence of truncation points with `n ≤ Mₙ`. Modulo the image of the
shift map, a family `b` is the family of the images in `Aₙ` of the sums, over `Mₙ ≤ k < Mₙ₊₁`, of
the images of `bₖ` under the composite transitions `Aₖ → A_{Mₙ}`: this is
`Functor.towerSum_sub_towerSum_comp`, evaluated at `b`. -/
private theorem sub_shift_towerSum (b : F.Product) {M : ℕ → ℕ} (hM : Monotone M)
    (h : ∀ n, n ≤ M n) (n : ℕ) :
    b n - F.shift (fun n ↦ (F.towerSum n n (M n)).hom
        ((ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv.hom b)) n =
      F.transitionOfLE (h n) ((F.towerSum (M n) (M n) (M (n + 1))).hom
        ((ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv.hom b)) := by
  have key := congr(ModuleCat.Hom.hom $(F.towerSum_sub_towerSum_comp (h n) (hM n.le_succ)
    (h (n + 1))) ((ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).inv.hom b))
  simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    ← transition_def, ← transitionOfLE_def] at key
  rw [shift_apply, key, piπ_piIsoPi_inv_apply, sub_sub_cancel]

/-- Every family that vanishes from some index `N` on lies in the image of the shift map. -/
theorem mem_range_shift_of_eq_zero_of_le {c : F.Product} (N : ℕ)
    (hc : ∀ n, N ≤ n → c n = 0) : c ∈ LinearMap.range F.shift := by
  refine ⟨_, funext fun n ↦ (sub_eq_zero.1 ((F.sub_shift_towerSum c (M := max N)
    (fun _ _ h ↦ max_le_max_left N h) (le_max_right N) n).trans ?_)).symm⟩
  rw [Functor.towerSum_eq_sum, ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_eq_zero, map_zero]
  intro k hk
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, piπ_piIsoPi_inv_apply,
    hc k ((le_max_left N n).trans (Finset.mem_Ico.1 hk).1), map_zero]

/-- If submodules `Bₙ ⊆ Aₙ` satisfy `Bₙ ⊆ φₙ(Bₙ₊₁)` from some index `N` on, then every family
`(cₙ)` with `cₙ ∈ Bₙ` for all `n ≥ N` lies in the image of the shift map. -/
theorem mem_range_shift_of_le_map (B : ∀ n, Submodule R (F.obj (op n))) (N : ℕ)
    (hB : ∀ n, N ≤ n → B n ≤ (B (n + 1)).map (F.transition n)) {c : F.Product}
    (hc : ∀ n, N ≤ n → c n ∈ B n) : c ∈ LinearMap.range F.shift := by
  -- From `N` on, `s n y ∈ Bₙ₊₁` lifts `y - cₙ`; the recursion `xₙ₊₁ = s n xₙ` then solves
  -- `δ(x)ₙ = cₙ` for `n ≥ N`, and the remaining difference is eventually zero.
  have hlift (n : ℕ) (hn : N ≤ n) (y : B n) : ∃ z : B (n + 1), F.transition n z = y - c n := by
    obtain ⟨z, hz, h⟩ := hB n hn (sub_mem y.property (hc n hn))
    exact ⟨⟨z, hz⟩, h⟩
  choose! s hs using hlift
  let x (n : ℕ) : B n := Nat.rec 0 s n
  -- The recursion step defining `x` computes definitionally.
  have hxs (n : ℕ) : x (n + 1) = s n (x n) := rfl
  have hx : c - F.shift (fun n ↦ (x n).val) ∈ LinearMap.range F.shift :=
    F.mem_range_shift_of_eq_zero_of_le N fun n hn ↦ by
      rw [Pi.sub_apply, shift_apply, hxs, hs n hn, sub_sub_cancel, sub_self]
  simpa using add_mem hx (LinearMap.mem_range_self F.shift fun n ↦ (x n).val)

/-- Let `Bₙ ⊆ Aₙ` be submodules such that, for every `n`, some composite transition `Aₘ → Aₙ` has
image in `Bₙ`. Then every family `(bₙ)` agrees with the image of some family under the shift
map modulo the `Bₙ`. -/
theorem exists_sub_shift_mem (B : ∀ n, Submodule R (F.obj (op n)))
    (hB : ∀ n, ∃ m, ∃ hnm : n ≤ m, LinearMap.range (F.transitionOfLE hnm) ≤ B n)
    (b : F.Product) : ∃ y : F.Product, ∀ n, b n - F.shift y n ∈ B n := by
  choose m hnm hm using hB
  -- Truncate at `Mₙ = max_{k ≤ n} mₖ`: the remainder comes from `A_{Mₙ}`, and `Mₙ ≥ mₙ`.
  have hy := F.sub_shift_towerSum b (partialSups m).monotone fun n ↦
    (hnm n).trans (le_partialSups m n)
  refine ⟨_, fun n ↦ Set.mem_of_eq_of_mem (hy n) (hm n ?_)⟩
  exact F.range_transitionOfLE_le (hnm n) (le_partialSups m n) (LinearMap.mem_range_self _ _)

/-- If every transition map of a tower from index `N` on is surjective, then its shift map is
surjective. -/
theorem shift_surjective_of_le (N : ℕ)
    (h : ∀ n, N ≤ n → Function.Surjective (F.transition n)) :
    Function.Surjective F.shift := fun b ↦
  F.mem_range_shift_of_le_map (fun _ ↦ ⊤) N
    (fun n hn ↦ by rw [Submodule.map_top, LinearMap.range_eq_top.2 (h n hn)]) fun _ _ ↦
      Submodule.mem_top

/-- If every transition map of a tower is surjective, then so is its shift map. -/
theorem shift_surjective (h : ∀ n, Function.Surjective (F.transition n)) :
    Function.Surjective F.shift :=
  F.shift_surjective_of_le 0 fun n _ ↦ h n

/-- **Eventually surjective towers have vanishing `lim¹`.** If every transition map `Aₙ₊₁ → Aₙ`
from index `N` on is surjective, then `lim¹ A` vanishes. -/
theorem subsingleton_limOne_of_surjective_of_le (N : ℕ)
    (h : ∀ n, N ≤ n → Function.Surjective (F.transition n)) : Subsingleton F.limOne :=
  F.subsingleton_limOne_iff.2 (F.shift_surjective_of_le N h)

/-- **Towers with surjective transitions have vanishing `lim¹`** (Stacks, Tag 07KW). -/
theorem subsingleton_limOne_of_surjective (h : ∀ n, Function.Surjective (F.transition n)) :
    Subsingleton F.limOne :=
  F.subsingleton_limOne_of_surjective_of_le 0 fun n _ ↦ h n

/-- **Lifting step by step to `lim A`.** Let `P k` be a property of elements of `Aₖ` such that
for every `k ≥ n`, every element of `Aₖ` with `P k` is the image under `φₖ` of an element of
`Aₖ₊₁` with `P (k + 1)`. Then every element of `Aₙ` with `P n` is the `n`th component of an
element of `lim A`. -/
theorem exists_limπ_eq_of_forall_exists_transition_eq (P : ∀ k, F.obj (op k) → Prop) {n : ℕ}
    (hP : ∀ k, n ≤ k → ∀ y, P k y → ∃ y', P (k + 1) y' ∧ F.transition k y' = y)
    {x : F.obj (op n)} (hx : P n x) : ∃ y : F.lim, F.limπ n y = x := by
  choose f hfP hf using hP
  -- Lifts `g j ∈ A_{n + j}` of `x`, each chosen as a preimage of the previous one.
  let g : ∀ j, {y : F.obj (op (n + j)) // P (n + j) y} := fun j ↦
    Nat.rec (motive := fun j ↦ {y : F.obj (op (n + j)) // P (n + j) y}) ⟨x, hx⟩
      (fun j y ↦ ⟨f (n + j) (Nat.le_add_right n j) y.val y.property, hfP _ _ _ _⟩) j
  -- The recursion step defining `g` computes definitionally.
  have hg (j : ℕ) : F.transition (n + j) (g (j + 1)).val = (g j).val := hf _ _ _ _
  have hgx (j : ℕ) : F.transitionOfLE (Nat.le_add_right n j) (g j).val = x := by
    induction j with
    | zero => exact LinearMap.congr_fun (F.transitionOfLE_refl n) x
    | succ j ih => rwa [← hg j, transitionOfLE_transition] at ih
  refine ⟨⟨fun k ↦ F.transitionOfLE (Nat.le_add_left k n) (g k).val,
    F.mem_lim.2 fun k ↦ ?_⟩, (F.limπ_apply n _).trans (hgx n)⟩
  rw [transition_transitionOfLE, ← hg k, transitionOfLE_transition]

/-- If every transition map of a tower from index `n` on is injective, then so is the projection
`lim A → Aₙ`. -/
theorem limπ_injective_of_le {n : ℕ} (h : ∀ k, n ≤ k → Function.Injective (F.transition k)) :
    Function.Injective (F.limπ n) := by
  simp only [transition_def, ← ModuleCat.mono_iff_injective] at h
  rw [← limCone_π_app]
  refine (ModuleCat.mono_iff_injective _).1 ?_
  exact F.isLimitLimCone.mono_π_app_of_exists_mono_map (op n) fun j ↦
    ⟨op (max n j.unop), (homOfLE (le_max_left _ _)).op, (homOfLE (le_max_right _ _)).op,
      Functor.map_homOfLE_op_mem (MorphismProperty.monomorphisms _) _ fun k hk _ ↦ h k hk⟩

/-- If every transition map of a tower from index `n` on is surjective, then so is the projection
`lim A → Aₙ`. -/
theorem limπ_surjective_of_le {n : ℕ} (h : ∀ k, n ≤ k → Function.Surjective (F.transition k)) :
    Function.Surjective (F.limπ n) := fun _ ↦
  F.exists_limπ_eq_of_forall_exists_transition_eq (fun _ _ ↦ True)
    (fun k hk y _ ↦ (h k hk y).imp fun _ hy ↦ ⟨trivial, hy⟩) trivial

/-- If every transition map of a tower is surjective, then so is every projection
`lim A → Aₙ`. -/
theorem limπ_surjective (h : ∀ n, Function.Surjective (F.transition n)) (n : ℕ) :
    Function.Surjective (F.limπ n) :=
  F.limπ_surjective_of_le fun k _ ↦ h k

/-- If every transition map of a tower from index `n` on is bijective, then so is the projection
`lim A → Aₙ`. -/
theorem limπ_bijective_of_le {n : ℕ} (h : ∀ k, n ≤ k → Function.Bijective (F.transition k)) :
    Function.Bijective (F.limπ n) :=
  ⟨F.limπ_injective_of_le fun k hk ↦ (h k hk).1, F.limπ_surjective_of_le fun k hk ↦ (h k hk).2⟩

end Basic

section Functoriality

variable {F G H : ModuleTower.{v} R}

/-- The linear map `∏ₙ Aₙ → ∏ₙ Bₙ` induced levelwise by a morphism of towers. -/
def productMap (f : F ⟶ G) : F.Product →ₗ[R] G.Product :=
  LinearMap.piMap fun n ↦ (f.app (op n)).hom

@[simp]
theorem productMap_apply (f : F ⟶ G) (x : F.Product) (n : ℕ) :
    productMap f x n = (f.app (op n)).hom (x n) :=
  (rfl)

@[simp]
theorem productMap_id : productMap (𝟙 F) = LinearMap.id :=
  (rfl)

@[simp]
theorem productMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    productMap (f ≫ g) = productMap g ∘ₗ productMap f :=
  (rfl)

/-- The composition law `productMap_comp`, applied to a family. -/
theorem productMap_comp_apply (f : F ⟶ G) (g : G ⟶ H) (x : F.Product) :
    productMap (f ≫ g) x = productMap g (productMap f x) :=
  (rfl)

@[simp]
theorem productMap_zero : productMap (0 : F ⟶ G) = 0 :=
  (rfl)

@[simp]
theorem productMap_add (f g : F ⟶ G) : productMap (f + g) = productMap f + productMap g :=
  (rfl)

/-- The product map of a morphism of towers is the componentwise map `Pi.map`. -/
theorem coe_productMap (f : F ⟶ G) : ⇑(productMap f) = Pi.map fun n ↦ (f.app (op n)).hom :=
  funext fun x ↦ funext fun n ↦ productMap_apply f x n

/-- A levelwise injective morphism of towers is injective on products. -/
theorem productMap_injective {f : F ⟶ G} (hf : ∀ n, Function.Injective (f.app (op n)).hom) :
    Function.Injective (productMap f) := by
  rw [coe_productMap]
  exact Function.Injective.piMap hf

/-- A levelwise surjective morphism of towers is surjective on products. -/
theorem productMap_surjective {g : G ⟶ H} (hg : ∀ n, Function.Surjective (g.app (op n)).hom) :
    Function.Surjective (productMap g) := by
  rw [coe_productMap]
  exact Function.Surjective.piMap hg

/-- A morphism of towers commutes with the composite transition maps. -/
theorem app_comp_transitionOfLE (f : F ⟶ G) {n k : ℕ} (h : n ≤ k) :
    (f.app (op n)).hom ∘ₗ F.transitionOfLE h = G.transitionOfLE h ∘ₗ (f.app (op k)).hom := by
  rw [transitionOfLE_def, transitionOfLE_def, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    f.naturality]

/-- A morphism of towers commutes with the transition maps. -/
theorem app_comp_transition (f : F ⟶ G) (n : ℕ) :
    (f.app (op n)).hom ∘ₗ F.transition n = G.transition n ∘ₗ (f.app (op (n + 1))).hom := by
  rw [← transitionOfLE_succ, ← transitionOfLE_succ, app_comp_transitionOfLE]

/-- The product map of a morphism of towers commutes with the shift maps. -/
theorem shift_natural (f : F ⟶ G) : G.shift ∘ₗ productMap f = productMap f ∘ₗ F.shift := by
  ext x n : 2
  simp only [LinearMap.comp_apply, shift_apply, productMap_apply, map_sub]
  rw [← LinearMap.comp_apply (f.app (op n)).hom, app_comp_transition, LinearMap.comp_apply]

/-- The naturality square `shift_natural`, applied to a family. -/
theorem shift_natural_apply (f : F ⟶ G) (x : F.Product) :
    G.shift (productMap f x) = productMap f (F.shift x) :=
  LinearMap.congr_fun (shift_natural f) x

/-- The linear map `lim A → lim B` induced by a morphism of towers. -/
def limMap (f : F ⟶ G) : F.lim →ₗ[R] G.lim :=
  (productMap f).restrict fun x hx ↦ by
    rw [lim_eq_ker, LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, shift_natural, LinearMap.comp_apply, hx, map_zero]

@[simp]
theorem coe_limMap_apply (f : F ⟶ G) (x : F.lim) :
    (limMap f x : G.Product) = productMap f x :=
  (rfl)

@[simp]
theorem limπ_comp_limMap (f : F ⟶ G) (n : ℕ) :
    G.limπ n ∘ₗ limMap f = (f.app (op n)).hom ∘ₗ F.limπ n :=
  (rfl)

@[simp]
theorem limMap_id : limMap (𝟙 F) = LinearMap.id :=
  (rfl)

@[simp]
theorem limMap_comp (f : F ⟶ G) (g : G ⟶ H) : limMap (f ≫ g) = limMap g ∘ₗ limMap f :=
  (rfl)

@[simp]
theorem limMap_zero : limMap (0 : F ⟶ G) = 0 :=
  (rfl)

@[simp]
theorem limMap_add (f g : F ⟶ G) : limMap (f + g) = limMap f + limMap g :=
  (rfl)

/-- If every transition map of `A` is surjective, a morphism of towers `A ⟶ B` is determined by
the map it induces on `lim`: every element of `Aₙ` lifts to `lim A`. -/
theorem limMap_inj (h : ∀ n, Function.Surjective (F.transition n)) {f g : F ⟶ G} :
    limMap f = limMap g ↔ f = g := by
  refine ⟨fun hfg ↦ ?_, congrArg limMap⟩
  ext ⟨n⟩ x
  obtain ⟨y, rfl⟩ := F.limπ_surjective h n x
  exact congr(($hfg y : G.Product) n)

/-- If a morphism of towers `A ⟶ B` is injective at arbitrarily large indices, then the induced
map `lim A → lim B` is injective. -/
theorem limMap_injective_of_cofinal {f : F ⟶ G}
    (hf : ∀ m, ∃ n, m ≤ n ∧ Function.Injective (f.app (op n)).hom) :
    Function.Injective (limMap f) := by
  intro x y hxy
  ext m
  obtain ⟨n, hmn, hn⟩ := hf m
  have hxn : (x : F.Product) n = (y : F.Product) n :=
    hn <| by simpa [coe_limMap_apply] using congr(($hxy : G.Product) n)
  rw [limπ_apply, limπ_apply, ← F.transitionOfLE_coe_lim x hmn,
    ← F.transitionOfLE_coe_lim y hmn, hxn]

/-- The first map of the six-term sequence: `lim A → lim B` is injective when every `Aₙ → Bₙ`
is. -/
theorem limMap_injective {f : F ⟶ G} (hf : ∀ n, Function.Injective (f.app (op n)).hom) :
    Function.Injective (limMap f) :=
  limMap_injective_of_cofinal fun m ↦ ⟨m, le_rfl, hf m⟩

/-- The linear equivalence `lim A ≃ lim B` induced by an isomorphism of towers. -/
def limEquivOfIso (e : F ≅ G) : F.lim ≃ₗ[R] G.lim :=
  LinearEquiv.ofLinearMap (limMap e.hom) (limMap e.inv)
    (by rw [← limMap_comp, e.inv_hom_id, limMap_id])
    (by rw [← limMap_comp, e.hom_inv_id, limMap_id])

@[simp]
theorem limEquivOfIso_apply (e : F ≅ G) (x : F.lim) : limEquivOfIso e x = limMap e.hom x :=
  (rfl)

@[simp]
theorem limEquivOfIso_symm_apply (e : F ≅ G) (x : G.lim) :
    (limEquivOfIso e).symm x = limMap e.inv x :=
  (rfl)

/-- A morphism of towers maps the image of the shift map into the image of the shift map. -/
theorem range_shift_le_comap (f : F ⟶ G) :
    LinearMap.range F.shift ≤ (LinearMap.range G.shift).comap (productMap f) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨productMap f x, by rw [← LinearMap.comp_apply, shift_natural, LinearMap.comp_apply]⟩

/-- The linear map `lim¹ A → lim¹ B` induced by a morphism of towers. -/
def limOneMap (f : F ⟶ G) : F.limOne →ₗ[R] G.limOne :=
  (LinearMap.range F.shift).mapQ (LinearMap.range G.shift) (productMap f) (range_shift_le_comap f)

@[simp]
theorem limOneMap_mk (f : F ⟶ G) (x : F.Product) :
    limOneMap f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (productMap f x) :=
  (rfl)

@[simp]
theorem limOneMap_id : limOneMap (𝟙 F) = LinearMap.id := by
  ext x
  simp

@[simp]
theorem limOneMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    limOneMap (f ≫ g) = limOneMap g ∘ₗ limOneMap f := by
  ext x
  simp

@[simp]
theorem limOneMap_zero : limOneMap (0 : F ⟶ G) = 0 := by
  ext x
  simp

@[simp]
theorem limOneMap_add (f g : F ⟶ G) : limOneMap (f + g) = limOneMap f + limOneMap g := by
  ext x
  simp

/-- A tower which is a direct sum of two towers with vanishing `lim¹` has vanishing `lim¹`. -/
theorem subsingleton_limOne_of_add_eq_id (hG : Subsingleton G.limOne) (hH : Subsingleton H.limOne)
    (p : F ⟶ G) (i : G ⟶ F) (q : F ⟶ H) (j : H ⟶ F) (h : p ≫ i + q ≫ j = 𝟙 F) :
    Subsingleton F.limOne := by
  refine ⟨fun x y ↦ ?_⟩
  have hx (z : F.limOne) : z = limOneMap i (limOneMap p z) + limOneMap j (limOneMap q z) := by
    have := LinearMap.congr_fun (congrArg limOneMap h) z
    simpa using this.symm
  rw [hx x, hx y, Subsingleton.elim (limOneMap p x) (limOneMap p y),
    Subsingleton.elim (limOneMap q x) (limOneMap q y)]

/-- If a morphism of towers `B ⟶ C` is surjective at arbitrarily large indices, then the induced
map `lim¹ B → lim¹ C` is surjective. -/
theorem limOneMap_surjective_of_cofinal {g : G ⟶ H}
    (hg : ∀ m, ∃ n, m ≤ n ∧ Function.Surjective (g.app (op n)).hom) :
    Function.Surjective (limOneMap g) := by
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  -- Modulo the image of the shift, `z` lies levelwise in the image of `g`: a composite transition
  -- from an index where `g` is surjective has image in the range of `g`.
  obtain ⟨x, hx⟩ := H.exists_sub_shift_mem (fun n ↦ LinearMap.range (g.app (op n)).hom)
    (fun m ↦ by
      obtain ⟨n, hmn, hn⟩ := hg m
      refine ⟨n, hmn, ?_⟩
      rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hn),
        ← app_comp_transitionOfLE]
      exact LinearMap.range_comp_le_range _ _) z
  choose y hy using hx
  have hy' : productMap g y = z - H.shift x := by
    ext n
    rw [productMap_apply, hy, Pi.sub_apply]
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  rw [limOneMap_mk, eq_comm, Submodule.Quotient.eq, hy', sub_sub_cancel]
  exact LinearMap.mem_range_self _ x

/-- The last map of the six-term sequence: `lim¹ B → lim¹ C` is surjective when every
`Bₙ → Cₙ` is. -/
theorem limOneMap_surjective {g : G ⟶ H} (hg : ∀ n, Function.Surjective (g.app (op n)).hom) :
    Function.Surjective (limOneMap g) :=
  limOneMap_surjective_of_cofinal fun m ↦ ⟨m, le_rfl, hg m⟩

/-- The linear equivalence `lim¹ A ≃ lim¹ B` induced by an isomorphism of towers. -/
def limOneEquivOfIso (e : F ≅ G) : F.limOne ≃ₗ[R] G.limOne :=
  LinearEquiv.ofLinearMap (limOneMap e.hom) (limOneMap e.inv)
    (by rw [← limOneMap_comp, e.inv_hom_id, limOneMap_id])
    (by rw [← limOneMap_comp, e.hom_inv_id, limOneMap_id])

@[simp]
theorem limOneEquivOfIso_apply (e : F ≅ G) (x : F.limOne) :
    limOneEquivOfIso e x = limOneMap e.hom x :=
  (rfl)

@[simp]
theorem limOneEquivOfIso_symm_apply (e : F ≅ G) (x : G.limOne) :
    (limOneEquivOfIso e).symm x = limOneMap e.inv x :=
  (rfl)

end Functoriality

section Const

variable (M : ModuleCat.{v} R)

/-- The transitions of a constant tower are identities. -/
@[simp]
theorem const_transition (n : ℕ) :
    transition ((Functor.const ℕᵒᵖ).obj M) n = (LinearMap.id : M →ₗ[R] M) := by
  rw [transition_def, Functor.const_obj_map]
  exact ModuleCat.hom_id

/-- Constant towers have vanishing `lim¹`. -/
theorem subsingleton_limOne_const : Subsingleton (limOne ((Functor.const ℕᵒᵖ).obj M)) :=
  subsingleton_limOne_of_surjective _ fun n ↦ by
    rw [const_transition]
    exact Function.surjective_id

/-- The map from `M` to the limit of the constant tower on `M` sending `x` to the constant family
with value `x`. -/
def constToLim : M →ₗ[R] lim ((Functor.const ℕᵒᵖ).obj M) :=
  limLift _ (fun _ ↦ (LinearMap.id : M →ₗ[R] M)) fun _ ↦ by
    rw [const_transition]
    exact LinearMap.id_comp _

/-- Every coordinate of the constant family with value `x` is `x`. -/
@[simp]
theorem constToLim_apply_coe (x : M) (n : ℕ) :
    (constToLim M x : Product ((Functor.const ℕᵒᵖ).obj M)) n = x :=
  coe_limLift_apply _ _ _ x n

/-- The map to the limit of the constant tower is natural in the module. -/
theorem constToLim_natural {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    constToLim N ∘ₗ f.hom = limMap ((Functor.const ℕᵒᵖ).map f) ∘ₗ constToLim M := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  simp only [LinearMap.comp_apply, coe_limMap_apply, productMap_apply, constToLim_apply_coe,
    Functor.const_map_app]

/-- Every element of the limit of a constant tower is a constant family. -/
theorem constToLim_bijective : Function.Bijective (constToLim M) :=
  -- `constToLim M` is by definition the `limLift` of the identities of `M`.
  limLift_bijective _ _ _ (N := 0) Function.injective_id fun m ↦
    ⟨m, le_rfl, Function.surjective_id⟩

end Const

end Ring

section SMul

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

end SMul

section SMulTower

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

variable (M) in
/-- The tower `M ←f M ←f ⋯` whose transition maps are multiplication by `f`. -/
@[expose] def smulTower (f : R) : ModuleTower.{v} R :=
  Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of R M) fun _ ↦ ModuleCat.ofHom (f • LinearMap.id)

/-- The transition maps of `M ←f M ←f ⋯` are multiplication by `f`. -/
@[simp]
theorem smulTower_transition (f : R) (n : ℕ) :
    (smulTower M f).transition n = (f • LinearMap.id : M →ₗ[R] M) := by
  simp only [smulTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  -- stated for the carrier `M` rather than `ModuleCat.of R M`
  exact ModuleCat.hom_ofHom _

end SMulTower

end ModuleTower

end TauCeti
