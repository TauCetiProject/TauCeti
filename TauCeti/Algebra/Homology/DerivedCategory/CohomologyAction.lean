/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.TwoSidedIdeal.Operations

/-!
# Cohomology actions, ghost ideals, ghost nilpotence, and derived endomorphism images

In a derived category `DerivedCategory C`, an endomorphism `f : End X` is called a *ghost* if it
induces zero on every cohomology object `H^i(X)`. A ghost can still be nonzero — even when `X` is a
direct sum of shifted objects — because positive `Ext` classes between different cohomology degrees
yield nonzero morphisms that vanish on all cohomology. For an object `X` with cohomology
concentrated in a bounded interval `[a, b]`, any product of more than `b - a` ghosts vanishes.
Consequently, for such `X`, the image of an algebra action `α : H →ₐ[R] End X` differs from its
image on cohomology by a nilpotent two-sided ideal of exponent at most `(b - a).toNat + 1` (when
`R` is a commutative ring, the quotient identification itself requires no cohomological bounds).

Over a commutative semiring `R`, `DerivedCategory.cohomologyAction` assumes `[Linear R C]`,
`[Linear R (DerivedCategory C)]`, and `[∀ i : ℤ, (homologyFunctor C i).Linear R]`, while
`AlgHom.imageGhostIdealQuotientEquivCohomologyImage` additionally assumes `[CommRing R]`. When
callers provide `[CommRing R]` and `[Linear R C]`, this module's public import of
`TauCeti.Algebra.Homology.DerivedCategory.Linear` (which publicly imports
`Mathlib.Algebra.Homology.DerivedCategory.Linear`) automatically supplies
`[Linear R (DerivedCategory C)]` and `[∀ i : ℤ, (homologyFunctor C i).Linear R]` from those
assumptions.

Main declarations:

* **Cohomology action and ghost ideal**:
  * `DerivedCategory.cohomologyActionRingHom` and `DerivedCategory.cohomologyAction`: for an
    object `X : DerivedCategory C`, the ring homomorphism
    `End X →+* ∀ i : ℤ, End ((homologyFunctor C i).obj X)` and (over a commutative semiring `R`
    with `[Linear R C]`, `[Linear R (DerivedCategory C)]`, and
    `[∀ i : ℤ, (homologyFunctor C i).Linear R]`) the `R`-algebra homomorphism
    `End X →ₐ[R] ∀ i : ℤ, End ((homologyFunctor C i).obj X)` sending `f` to `(H^i(f))_i`.
  * `CategoryTheory.End.IsGhost`: predicate asserting that an endomorphism `f : End X` induces
    zero on every `H^i(X)`, closed under `0`, `+`, `-`, and left/right multiplication
    (`IsGhost.add`, `IsGhost.neg`, `IsGhost.mul_left`, `IsGhost.mul_right`).
  * `DerivedCategory.ghostIdeal`: the two-sided ideal of ghosts in `End X`, defined via
    `TwoSidedIdeal.ker X.cohomologyActionRingHom` independently of any coefficient ring `R`.
* **Ghost nilpotence and annihilator bounds**:
  * `DerivedCategory.exists_comp_truncLEι_eq_mul_asHom_of_homologyFunctor_map_eq_zero`:
    if `e : End X` factors through `τ_{≤ b₁} X ⟶ X` and `f : End X` induces zero on `H^{b₁}(X)`,
    then `f * e` factors through `τ_{≤ b₀} X ⟶ X` whenever `b₀ + 1 = b₁`.
  * `DerivedCategory.exists_comp_truncLEι_eq_list_prod_asHom_of_isLE_of_homologyFunctor_map_eq_zero`
    (when `X.IsLE b` and `a + l.length = b`): an ordered product `l.prod` of endomorphisms acting by
    zero on `H^i(X)` for `a < i ≤ b` factors through `τ_{≤ a} X ⟶ X`.
  * `DerivedCategory.list_prod_eq_zero_of_isGE_of_isLE_of_homologyFunctor_map_eq_zero` and
    `DerivedCategory.list_prod_ofFn_eq_zero_of_isGE_of_isLE_of_isGhost`: if `X` is
    concentrated in `[a, b]` (`X.IsGE a`, `X.IsLE b`), every ordered product of more than `b - a`
    ghosts in `End X` vanishes (in particular, any ordered product of `(b - a).toNat + 1` ghosts
    vanishes).
  * `DerivedCategory.actionGhostKer`: for any ring homomorphism `α : F`
    (`[RingHomClass F H (End X)]`), the two-sided ideal of elements of `H` sent to ghosts in
    `End X`, containing `RingHom.ker α` (`DerivedCategory.ker_le_actionGhostKer`).
  * `DerivedCategory.exists_comp_truncLEι_of_isLE_of_le_actionGhostKer_of_mem_pow`: for `X`
    concentrated in degrees `≤ b` (`X.IsLE b`), any ideal `I ≤ actionGhostKer α`, and `a + n = b`,
    every `x ∈ I ^ n` acts via a morphism factoring through `τ_{≤ a} X ⟶ X`.
  * `DerivedCategory.pow_le_ker_of_le_actionGhostKer`: if `X` is concentrated in `[a, b]`
    (`X.IsGE a`, `X.IsLE b`) and `I ≤ actionGhostKer α`, then `I ^ n ≤ RingHom.ker α` whenever
    `b < a + n`.
  * `DerivedCategory.ghostIdeal_asIdeal_pow_eq_bot`, `AlgHom.imageGhostIdeal` (with
    `Ideal.comap α.rangeRestrict α.imageGhostIdeal = actionGhostKer α` via
    `AlgHom.comap_rangeRestrict_imageGhostIdeal`), and `AlgHom.imageGhostIdeal_pow_eq_bot`: when
    `X` is concentrated in `[a, b]` (`X.IsGE a`, `X.IsLE b`) and `b < a + n`, both
    `X.ghostIdeal.asIdeal ^ n` and `α.imageGhostIdeal ^ n` vanish (in particular, both are nilpotent
    of exponent at most `(b - a).toNat + 1`).
  * `AlgHom.imageGhostIdealQuotientEquivCohomologyImage`: over a commutative ring `R` (with the
    same linearity instances) and without cohomological boundedness assumptions on `X`, the
    quotient `α.range ⧸ α.imageGhostIdeal` is isomorphic as an `R`-algebra to
    `((X.cohomologyAction R).comp α).range`.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, and J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. (2) 197 (2023),
  897–1113, §2.2.3 and Lemma 2.2.4, pp. 920–921.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe t' t w v u

namespace DerivedCategory

section CohomologyAction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The ring homomorphism `End X →+* ∀ i : ℤ, End ((homologyFunctor C i).obj X)` sending a derived
endomorphism `f` to its induced family of cohomology endomorphisms `(H^i(f))_i`. -/
noncomputable def cohomologyActionRingHom (X : DerivedCategory C) :
    End X →+* ∀ i : ℤ, End ((homologyFunctor C i).obj X) :=
  RingHom.pi fun i ↦ (homologyFunctor C i).mapEndRingHom X

/-- Applying `cohomologyActionRingHom` at degree `i` gives `(homologyFunctor C i).map f.asHom`. -/
@[simp]
theorem cohomologyActionRingHom_apply_asHom (X : DerivedCategory C) (f : End X) (i : ℤ) :
    (X.cohomologyActionRingHom f i).asHom = (homologyFunctor C i).map f.asHom := by
  simp [cohomologyActionRingHom]

/-- The two-sided ideal of ghost endomorphisms of `X : DerivedCategory C`. -/
noncomputable def ghostIdeal (X : DerivedCategory C) : TwoSidedIdeal (End X) :=
  TwoSidedIdeal.ker X.cohomologyActionRingHom

section Linear

variable (X : DerivedCategory C) (R : Type t) [CommSemiring R] [Linear R C]
  [Linear R (DerivedCategory C)] [∀ i : ℤ, (homologyFunctor C i).Linear R]

/-- The `R`-algebra homomorphism `End X →ₐ[R] ∀ i : ℤ, End ((homologyFunctor C i).obj X)` sending
a derived endomorphism `f` to its induced family of cohomology endomorphisms `(H^i(f))_i`. -/
noncomputable def cohomologyAction :
    End X →ₐ[R] ∀ i : ℤ, End ((homologyFunctor C i).obj X) :=
  AlgHom.pi fun i ↦ (homologyFunctor C i).mapEndAlgHom R X

/-- Applying `cohomologyAction` at degree `i` gives `(homologyFunctor C i).map f.asHom`. -/
@[simp]
theorem cohomologyAction_apply_asHom (f : End X) (i : ℤ) :
    (X.cohomologyAction R f i).asHom = (homologyFunctor C i).map f.asHom := by
  simp [cohomologyAction]

/-- The underlying ring homomorphism of `X.cohomologyAction R` is `X.cohomologyActionRingHom`. -/
@[simp]
theorem cohomologyAction_toRingHom :
    (X.cohomologyAction R : End X →+* ∀ i : ℤ, End ((homologyFunctor C i).obj X)) =
      X.cohomologyActionRingHom := by
  ext f i
  simp

/-- The two-sided kernel of `X.cohomologyAction R` is `X.ghostIdeal`, independently of `R`. -/
theorem twoSidedIdeal_ker_cohomologyAction :
    TwoSidedIdeal.ker (X.cohomologyAction R).toRingHom = X.ghostIdeal := by
  rw [AlgHom.toRingHom_eq_coe, cohomologyAction_toRingHom, ghostIdeal]

end Linear

end CohomologyAction

end DerivedCategory

namespace CategoryTheory.End

open DerivedCategory

section Ghost

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An endomorphism `f : End X` in `DerivedCategory C` is a ghost if it induces zero on every
cohomology object `H^i(X)`. -/
def IsGhost {X : DerivedCategory C} (f : End X) : Prop :=
  ∀ i : ℤ, (homologyFunctor C i).map f.asHom = 0

/-- Characterization of `End.IsGhost`. -/
theorem isGhost_iff {X : DerivedCategory C} {f : End X} :
    f.IsGhost ↔ ∀ i : ℤ, (homologyFunctor C i).map f.asHom = 0 :=
  Iff.rfl

/-- An endomorphism is a ghost if and only if it lies in the kernel of
`DerivedCategory.cohomologyActionRingHom`. -/
theorem isGhost_iff_cohomologyActionRingHom_eq_zero {X : DerivedCategory C} {f : End X} :
    f.IsGhost ↔ X.cohomologyActionRingHom f = 0 := by
  constructor
  · intro hf
    ext i
    simpa [DerivedCategory.cohomologyActionRingHom_apply_asHom] using hf i
  · intro hf i
    simpa [DerivedCategory.cohomologyActionRingHom_apply_asHom] using
      congrArg (fun g ↦ (g i).asHom) hf

/-- The zero endomorphism is a ghost. -/
@[simp]
theorem isGhost_zero {X : DerivedCategory C} : (0 : End X).IsGhost := by
  intro i
  simp

/-- A ghost endomorphism on an object concentrated in a single degree `n` vanishes. -/
theorem IsGhost.eq_zero_of_isLE_of_isGE {X : DerivedCategory C} {f : End X} (hf : f.IsGhost)
    (n : ℤ) [X.IsLE n] [X.IsGE n] : f = 0 :=
  End.ext <| (homologyFunctor_map_eq_zero_iff_of_isLE_of_isGE f.asHom n).mp (hf n)

section Linear

variable (R : Type t) [CommSemiring R] [Linear R C] [Linear R (DerivedCategory C)]
  [∀ i : ℤ, (homologyFunctor C i).Linear R]

/-- An endomorphism is a ghost if and only if it lies in the kernel of `cohomologyAction`. -/
theorem isGhost_iff_cohomologyAction_eq_zero {X : DerivedCategory C} {f : End X} :
    f.IsGhost ↔ X.cohomologyAction R f = 0 := by
  rw [isGhost_iff_cohomologyActionRingHom_eq_zero, ← X.cohomologyAction_toRingHom R,
    AlgHom.coe_toRingHom]

end Linear

end Ghost

end CategoryTheory.End

namespace DerivedCategory

section GhostMembership

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An endomorphism belongs to `X.ghostIdeal` if and only if it is a ghost. -/
@[simp]
theorem mem_ghostIdeal_iff {X : DerivedCategory C} {f : End X} :
    f ∈ X.ghostIdeal ↔ f.IsGhost := by
  rw [ghostIdeal, TwoSidedIdeal.mem_ker, End.isGhost_iff_cohomologyActionRingHom_eq_zero]

/-- If `X` is concentrated in a single degree `n`, then `X.ghostIdeal = ⊥`. -/
theorem ghostIdeal_eq_bot_of_isGE_of_isLE {X : DerivedCategory C} (n : ℤ)
    [X.IsGE n] [X.IsLE n] : X.ghostIdeal = ⊥ := by
  ext f
  simp only [mem_ghostIdeal_iff, TwoSidedIdeal.mem_bot]
  exact ⟨fun hf ↦ hf.eq_zero_of_isLE_of_isGE n, fun hf ↦ by simp [hf]⟩

end GhostMembership

end DerivedCategory

namespace CategoryTheory.End

open DerivedCategory

section GhostClosure

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The sum of two ghost endomorphisms is a ghost. -/
theorem IsGhost.add {X : DerivedCategory C} {f g : End X} (hf : f.IsGhost) (hg : g.IsGhost) :
    (f + g).IsGhost :=
  mem_ghostIdeal_iff.mp <|
    X.ghostIdeal.add_mem (mem_ghostIdeal_iff.mpr hf) (mem_ghostIdeal_iff.mpr hg)

/-- The negation of a ghost endomorphism is a ghost. -/
theorem IsGhost.neg {X : DerivedCategory C} {f : End X} (hf : f.IsGhost) :
    (-f).IsGhost :=
  mem_ghostIdeal_iff.mp <| X.ghostIdeal.neg_mem (mem_ghostIdeal_iff.mpr hf)

/-- A left multiple of a ghost endomorphism is a ghost. -/
theorem IsGhost.mul_left {X : DerivedCategory C} {f : End X} (hf : f.IsGhost) (g : End X) :
    (g * f).IsGhost :=
  mem_ghostIdeal_iff.mp <| X.ghostIdeal.mul_mem_left g f (mem_ghostIdeal_iff.mpr hf)

/-- A right multiple of a ghost endomorphism is a ghost. -/
theorem IsGhost.mul_right {X : DerivedCategory C} {f : End X} (hf : f.IsGhost) (g : End X) :
    (f * g).IsGhost :=
  mem_ghostIdeal_iff.mp <| X.ghostIdeal.mul_mem_right f g (mem_ghostIdeal_iff.mpr hf)

end GhostClosure

end CategoryTheory.End

namespace DerivedCategory

section GhostNilpotence

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If `e : End X` factors through `τ_{≤ b₁} X ⟶ X` and `f : End X` induces zero on `H^{b₁}(X)`,
then `f * e` factors through `τ_{≤ b₀} X ⟶ X` whenever `b₀ + 1 = b₁`. -/
theorem exists_comp_truncLEι_eq_mul_asHom_of_homologyFunctor_map_eq_zero
    {X : DerivedCategory C}
    (b₀ b₁ : ℤ) {f e : End X} (hf : (homologyFunctor C b₁).map f.asHom = 0)
    (he : ∃ g : X ⟶ (TStructure.t.truncLE b₁).obj X,
      g ≫ (TStructure.t.truncLEι b₁).app X = e.asHom)
    (hb : b₀ + 1 = b₁ := by lia) :
    ∃ g : X ⟶ (TStructure.t.truncLE b₀).obj X,
      g ≫ (TStructure.t.truncLEι b₀).app X = (f * e).asHom := by
  obtain ⟨g, hg⟩ := he
  have hcomp : (homologyFunctor C b₁).map ((TStructure.t.truncLEι b₁).app X ≫ f.asHom) = 0 := by
    rw [Functor.map_comp, hf, comp_zero]
  obtain ⟨u, hu⟩ := exists_comp_truncLEι_of_isLE_of_homologyFunctor_map_eq_zero
    ((TStructure.t.truncLEι b₁).app X ≫ f.asHom) b₀ b₁ hcomp hb
  refine ⟨g ≫ u, ?_⟩
  rw [Category.assoc, hu, ← Category.assoc, hg, End.mul_asHom]

/-- If `X` is concentrated in degrees `≤ b`, `I` acts by zero on `H^i(X)` for `a < i ≤ b`, and
`a + n = b`, then every `x ∈ I ^ n` acts via a morphism factoring through `τ_{≤ a} X ⟶ X`. -/
private theorem exists_comp_truncLEι_of_isLE_of_mem_pow {H : Type t} [Semiring H]
    {X : DerivedCategory C} {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)]
    (α : F) (I : Ideal H) (a b : ℤ) [X.IsLE b]
    (hI : ∀ r ∈ I, ∀ i : ℤ, a < i → i ≤ b → (homologyFunctor C i).map (α r).asHom = 0)
    (n : ℕ) {x : H} (hx : x ∈ I ^ n) (hab : a + n = b := by lia) :
    ∃ g : X ⟶ (TStructure.t.truncLE a).obj X,
      g ≫ (TStructure.t.truncLEι a).app X = (α x).asHom := by
  induction n generalizing a x with
  | zero =>
    obtain rfl : a = b := by lia
    exact ⟨TStructure.t.liftTruncLE (α x).asHom a, TStructure.t.liftTruncLE_ι (α x).asHom a⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [Submodule.pow_one] at hx
      exact exists_comp_truncLEι_of_isLE_of_homologyFunctor_map_eq_zero (α x).asHom a b
        (hI x hx b (by lia) le_rfl) (by lia)
    | succ n =>
      rw [Submodule.pow_succ' _ (Nat.succ_ne_zero n)] at hx
      refine Submodule.mul_induction_on hx (fun r hr y hy ↦ ?_) (fun y z hy hz ↦ ?_)
      · have hr' : (homologyFunctor C (a + 1)).map (α r).asHom = 0 :=
          hI r hr (a + 1) (by lia) (by lia)
        rw [map_mul]
        exact exists_comp_truncLEι_eq_mul_asHom_of_homologyFunctor_map_eq_zero a (a + 1) hr'
          (ih (a + 1) (fun s hs i hi₁ hi₂ ↦ hI s hs i (by lia) hi₂) hy (by lia))
      · obtain ⟨g₁, hg₁⟩ := hy
        obtain ⟨g₂, hg₂⟩ := hz
        refine ⟨g₁ + g₂, ?_⟩
        rw [Preadditive.add_comp, hg₁, hg₂, map_add, End.add_asHom]

/-- If `X` is concentrated in degrees `≤ b` and every `f ∈ l` induces zero on `H^i(X)` for
`a < i ≤ b` (where `a + l.length = b`), then the ordered product `l.prod` factors through
`τ_{≤ a} X ⟶ X`. -/
theorem exists_comp_truncLEι_eq_list_prod_asHom_of_isLE_of_homologyFunctor_map_eq_zero
    {X : DerivedCategory C} (a b : ℤ) [X.IsLE b] (l : List (End X))
    (hl : ∀ f ∈ l, ∀ i : ℤ, a < i → i ≤ b → (homologyFunctor C i).map f.asHom = 0)
    (hab : a + l.length = b := by lia) :
    ∃ g : X ⟶ (TStructure.t.truncLE a).obj X,
      g ≫ (TStructure.t.truncLEι a).app X = l.prod.asHom := by
  let φ : End X →+* ∀ i : {i : ℤ // a < i ∧ i ≤ b}, End ((homologyFunctor C i.val).obj X) :=
    RingHom.pi fun i ↦ (homologyFunctor C i.val).mapEndRingHom X
  have hlker : ∀ f ∈ l, f ∈ RingHom.ker φ := fun f hf ↦ by
    rw [RingHom.mem_ker]
    ext i
    simpa [φ] using hl f hf i.val i.property.1 i.property.2
  exact exists_comp_truncLEι_of_isLE_of_mem_pow (RingHom.id (End X)) (RingHom.ker φ) a b
    (fun r hr i hi₁ hi₂ ↦ by
      simpa [φ] using congrArg (fun g ↦ (g ⟨i, hi₁, hi₂⟩).asHom) (RingHom.mem_ker.mp hr))
    l.length (Ideal.list_prod_mem_pow hlker) hab

/-- The action ghost kernel of a ring homomorphism `α : F` (`[RingHomClass F H (End X)]`),
consisting of all `h : H` whose image `α h` acts by zero on every cohomology object `H^i(X)`. -/
noncomputable def actionGhostKer {H : Type t} [Semiring H] {X : DerivedCategory C}
    {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)] (α : F) : Ideal H :=
  Ideal.comap α X.ghostIdeal.asIdeal

/-- An element belongs to `actionGhostKer α` if and only if its image under `α` is a ghost. -/
@[simp]
theorem mem_actionGhostKer_iff {H : Type t} [Semiring H] {X : DerivedCategory C}
    {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)] {α : F} {h : H} :
    h ∈ actionGhostKer α ↔ (α h).IsGhost := by
  rw [actionGhostKer, Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, mem_ghostIdeal_iff]

/-- The action ghost kernel of `α` is a two-sided ideal of `H`. -/
instance actionGhostKer_isTwoSided {H : Type t} [Semiring H] {X : DerivedCategory C}
    {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)] (α : F) :
    (actionGhostKer α).IsTwoSided := by
  unfold actionGhostKer
  infer_instance

/-- The kernel of `α` is contained in the action ghost kernel of `α`. -/
theorem ker_le_actionGhostKer {H : Type t} [Semiring H] {X : DerivedCategory C}
    {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)] (α : F) :
    RingHom.ker α ≤ actionGhostKer α :=
  Ideal.ker_le_comap α

/-- If `X` is concentrated in degrees `≤ b` and `I ≤ actionGhostKer α`, then every `x ∈ I ^ n`
acts via a morphism factoring through `τ_{≤ a} X ⟶ X` whenever `a + n = b`. -/
theorem exists_comp_truncLEι_of_isLE_of_le_actionGhostKer_of_mem_pow {H : Type t} [Semiring H]
    {X : DerivedCategory C} {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)]
    (α : F) (I : Ideal H) (a b : ℤ) [X.IsLE b] (hI : I ≤ actionGhostKer α) (n : ℕ) {x : H}
    (hx : x ∈ I ^ n) (hab : a + n = b := by lia) :
    ∃ g : X ⟶ (TStructure.t.truncLE a).obj X,
      g ≫ (TStructure.t.truncLEι a).app X = (α x).asHom :=
  exists_comp_truncLEι_of_isLE_of_mem_pow α I a b
    (fun _ hr i _ _ ↦ mem_actionGhostKer_iff.mp (hI hr) i) n hx hab

/-- Action-annihilator bound (Allen et al., Lemma 2.2.4): if `X` is concentrated in `[a, b]` and
`I ≤ actionGhostKer α`, then `I ^ n ≤ RingHom.ker α` whenever `b < a + n`. -/
theorem pow_le_ker_of_le_actionGhostKer {H : Type t} [Semiring H] {X : DerivedCategory C}
    {F : Type*} [FunLike F H (End X)] [RingHomClass F H (End X)] (α : F) (I : Ideal H)
    (a b : ℤ) [X.IsGE a] [X.IsLE b] (n : ℕ) (hI : I ≤ actionGhostKer α) (hn : b < a + n) :
    I ^ n ≤ RingHom.ker α := by
  intro x hx
  obtain ⟨g, hg⟩ :=
    exists_comp_truncLEι_of_isLE_of_le_actionGhostKer_of_mem_pow α I (b - n) b hI n hx
  have hz : IsZero ((TStructure.t.truncLE (b - n)).obj X) :=
    TStructure.t.isZero ((TStructure.t.truncLE (b - n)).obj X) (b - n) a (by omega)
  rw [RingHom.mem_ker]
  apply End.ext
  rw [← hg, hz.eq_of_tgt g 0, zero_comp, End.zero_asHom]

/-- If `X` is concentrated in `[a, b]` and `b < a + n`, then `X.ghostIdeal.asIdeal ^ n = ⊥`. -/
theorem ghostIdeal_asIdeal_pow_eq_bot {X : DerivedCategory C} (a b : ℤ) [X.IsGE a] [X.IsLE b]
    (n : ℕ) (hn : b < a + n) :
    X.ghostIdeal.asIdeal ^ n = ⊥ := by
  refine le_bot_iff.mp <|
    (pow_le_ker_of_le_actionGhostKer (RingHom.id (End X)) X.ghostIdeal.asIdeal a b n ?_ hn).trans
      fun _ hx ↦ Ideal.mem_bot.mpr (by simpa using RingHom.mem_ker.mp hx)
  intro x hx
  rw [mem_actionGhostKer_iff, RingHom.id_apply, ← mem_ghostIdeal_iff]
  exact TwoSidedIdeal.mem_asIdeal.mp hx

/-- Ghost nilpotence for arbitrary ordered lists: if `X` is concentrated in `[a, b]` and every
`f ∈ l` acts by zero on `H^i(X)` for `a ≤ i ≤ b`, then `l.prod = 0` whenever `b < a + l.length`. -/
theorem list_prod_eq_zero_of_isGE_of_isLE_of_homologyFunctor_map_eq_zero
    {X : DerivedCategory C} (a b : ℤ) [X.IsGE a] [X.IsLE b] (l : List (End X))
    (hl : ∀ f ∈ l, ∀ i : ℤ, a ≤ i → i ≤ b → (homologyFunctor C i).map f.asHom = 0)
    (hlen : b < a + l.length) :
    l.prod = 0 := by
  have hlmem : ∀ f ∈ l, f ∈ X.ghostIdeal.asIdeal := fun f hf ↦ by
    rw [TwoSidedIdeal.mem_asIdeal, mem_ghostIdeal_iff]
    intro i
    rcases lt_or_ge i a with hlt | hia
    · exact (isZero_of_isGE X a i hlt).eq_of_src _ _
    · rcases le_or_gt i b with hib | hgt
      · exact hl f hf i hia hib
      · exact (isZero_of_isLE X b i hgt).eq_of_src _ _
  have hmem : l.prod ∈ X.ghostIdeal.asIdeal ^ l.length := Ideal.list_prod_mem_pow hlmem
  rw [ghostIdeal_asIdeal_pow_eq_bot a b l.length hlen, Ideal.mem_bot] at hmem
  exact hmem

/-- Ghost nilpotence (Allen et al., Lemma 2.2.4): if `X` is concentrated in `[a, b]`, then every
ordered product of `(b - a).toNat + 1` ghost endomorphisms of `X` vanishes. -/
theorem list_prod_ofFn_eq_zero_of_isGE_of_isLE_of_isGhost {X : DerivedCategory C}
    (a b : ℤ) [X.IsGE a] [X.IsLE b] (fs : Fin ((b - a).toNat + 1) → End X)
    (hfs : ∀ j, (fs j).IsGhost) :
    (List.ofFn fs).prod = 0 := by
  refine list_prod_eq_zero_of_isGE_of_isLE_of_homologyFunctor_map_eq_zero a b (List.ofFn fs)
    (fun f hf i _ _ ↦ ?_) (by simp; omega)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
  exact hfs j i

end GhostNilpotence

end DerivedCategory

namespace AlgHom

open DerivedCategory

section ImageGhost

variable {R : Type t} [CommSemiring R] {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [Linear R (DerivedCategory C)]

/-- The image ghost ideal of an `R`-algebra action `α : H →ₐ[R] CategoryTheory.End X`, consisting
of all elements of `α.range` that act by zero on every cohomology object `H^i(X)`. -/
noncomputable def imageGhostIdeal {H : Type t'} [Semiring H] [Algebra R H]
    {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) : Ideal α.range :=
  actionGhostKer α.range.val

/-- An element of `α.range` belongs to `α.imageGhostIdeal` if and only if it is a ghost. -/
@[simp]
theorem mem_imageGhostIdeal_iff {H : Type t'} [Semiring H] [Algebra R H]
    {X : DerivedCategory C} {α : H →ₐ[R] CategoryTheory.End X} {x : α.range} :
    x ∈ α.imageGhostIdeal ↔ x.val.IsGhost := by
  rw [imageGhostIdeal, mem_actionGhostKer_iff, Subalgebra.coe_val]

/-- The image ghost ideal of `α` is a two-sided ideal of `α.range`. -/
instance imageGhostIdeal_isTwoSided {H : Type t'} [Semiring H] [Algebra R H]
    {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) :
    α.imageGhostIdeal.IsTwoSided := by
  unfold imageGhostIdeal
  infer_instance

/-- Pulling `α.imageGhostIdeal` back along `α.rangeRestrict` recovers `actionGhostKer α`. -/
@[simp]
theorem comap_rangeRestrict_imageGhostIdeal {H : Type t'} [Semiring H] [Algebra R H]
    {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) :
    Ideal.comap α.rangeRestrict α.imageGhostIdeal = actionGhostKer α := by
  ext h
  simp

/-- If `X` is concentrated in `[a, b]` and `b < a + n`, then `α.imageGhostIdeal ^ n = ⊥`. -/
theorem imageGhostIdeal_pow_eq_bot {H : Type t'} [Semiring H] [Algebra R H]
    {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) (a b : ℤ) [X.IsGE a]
    [X.IsLE b] (n : ℕ) (hn : b < a + n) :
    α.imageGhostIdeal ^ n = ⊥ :=
  le_bot_iff.mp <|
    (pow_le_ker_of_le_actionGhostKer α.range.val α.imageGhostIdeal a b n le_rfl hn).trans
      fun _ hx ↦ Ideal.mem_bot.mpr (Subtype.ext (by simpa using RingHom.mem_ker.mp hx))

end ImageGhost

section ImageGhostKer

variable {R : Type t} [CommSemiring R] {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [Linear R C] [Linear R (DerivedCategory C)]
  [∀ i : ℤ, (homologyFunctor C i).Linear R]

/-- The image ghost ideal of `α` equals the kernel of `X.cohomologyAction R` restricted to
`α.range`. -/
theorem imageGhostIdeal_eq_ker_cohomologyAction_comp_val {H : Type t'} [Semiring H]
    [Algebra R H] {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) :
    α.imageGhostIdeal = RingHom.ker ((X.cohomologyAction R).comp α.range.val) := by
  rw [imageGhostIdeal, actionGhostKer, ghostIdeal, TwoSidedIdeal.asIdeal_ker,
    ← X.cohomologyAction_toRingHom R, RingHom.ker_coe_toRingHom, AlgHom.comap_ker]

end ImageGhostKer

section CohomologyImageQuotient

variable {R : Type t} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [Linear R C] [Linear R (DerivedCategory C)]
  [∀ i : ℤ, (homologyFunctor C i).Linear R]

/-- The cohomology image quotient equivalence: the quotient of the derived image `α.range` by its
image ghost ideal is isomorphic as an `R`-algebra to the cohomology image
`((X.cohomologyAction R).comp α).range`. -/
noncomputable def imageGhostIdealQuotientEquivCohomologyImage {H : Type t'} [Semiring H]
    [Algebra R H] {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X) :
    (α.range ⧸ α.imageGhostIdeal) ≃ₐ[R] ((X.cohomologyAction R).comp α).range :=
  (Ideal.quotientEquivAlgOfEq R (α.imageGhostIdeal_eq_ker_cohomologyAction_comp_val)).trans <|
  (Ideal.quotientKerEquivRange ((X.cohomologyAction R).comp α.range.val)).trans <|
    Subalgebra.equivOfEq _ _ (by rw [Subalgebra.range_comp_val, ← AlgHom.range_comp])

/-- Applying `α.imageGhostIdealQuotientEquivCohomologyImage` to the class of `x : α.range` gives
`X.cohomologyAction R x.val`. -/
@[simp]
theorem imageGhostIdealQuotientEquivCohomologyImage_mk_val {H : Type t'} [Semiring H]
    [Algebra R H] {X : DerivedCategory C} (α : H →ₐ[R] CategoryTheory.End X)
    (x : α.range) :
    (α.imageGhostIdealQuotientEquivCohomologyImage
      (Ideal.Quotient.mk α.imageGhostIdeal x)).val = X.cohomologyAction R x.val := by
  simp [imageGhostIdealQuotientEquivCohomologyImage, Ideal.quotientKerEquivRange]

end CohomologyImageQuotient

end AlgHom
