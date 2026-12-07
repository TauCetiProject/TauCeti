/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Examples
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.TransverseSection

/-!
# Local bisections of Lie groupoids

A local bisection of a Lie groupoid `C ⇉ C₀` over an open set `U` of objects is a smooth choice,
for every object `x ∈ U`, of an arrow `σ x` with source `x`, whose target map `x ↦ t(σ x)` is a
diffeomorphism from `U` onto an open set of objects. Here the arrow `σ x : x ⟶ φ x` is typed by
its target `φ x`, so that the source condition `s ∘ σ = id` holds by construction and the target
map is `φ` itself; `TauCeti.IsLocalBisection I J σ U` asks that `U` be open, that the total arrow
`x ↦ ⟨x, φ x, σ x⟩` be smooth on `U`, and that `φ` be an injective local diffeomorphism on `U`.

Local bisections are the local symmetries of a Lie groupoid. They form a pseudogroup:

* the units form a local bisection over all objects (`TauCeti.isLocalBisection_id`), and a local
  bisection restricts to every open subset (`TauCeti.IsLocalBisection.mono`);
* the pointwise product `x ↦ τ x ≫ σ (ψ x)` of two local bisections, the geometric product
  `σ(ψ(x)) τ(x)`, is a local bisection where defined (`TauCeti.IsLocalBisection.comp`);
* the inverse arrows `inv (σ x) : φ x ⟶ x`, indexed by their source `φ x`, form a local bisection
  `TauCeti.bisectionInv σ U` over `φ '' U` (`TauCeti.IsLocalBisection.inv`), with object map the
  inverse of `φ` (`Set.InjOn.leftInvOn_bisectionInvMap`, `TauCeti.mk_bisectionInv`).

A local bisection acts on arrows by left translation `g ↦ g ≫ σ (t g)`, the geometric product
`σ(t(g)) g` (`TauCeti.bisectionLeftMul`). Left translation preserves sources, intertwines targets
with `φ`, and turns the pseudogroup operations into composition and inversion of maps. For a
local bisection it is a partial diffeomorphism of the arrow manifold from `t⁻¹(U)` onto
`t⁻¹(φ(U))`, with inverse the left translation by the inverse bisection
(`TauCeti.IsLocalBisection.leftMulPartialDiffeomorph`). It thus carries source fibres to source
fibres diffeomorphically while moving their targets along `φ`; this is how translations along
bisections compare the geometry of a Lie groupoid at different arrows.

Every arrow `g` of a Lie groupoid lies on a local bisection
(`TauCeti.IsLieGroupoid.exists_isLocalBisection`). The kernels `ker ds_g` and `ker dt_g` have the
same dimension, so they have a common complement, and a slice through `g` in that direction is a
local section of the source along which the target is a local diffeomorphism
(`TauCeti.exists_contMDiffOn_section_isLocalDiffeomorphOn_comp`). Such a local section is a local
bisection once its arrows are typed by their targets (`TauCeti.exists_isLocalBisection_of_section`).

For the pair groupoid every arrow between two objects is unique, so a local bisection is the same
as an injective local diffeomorphism of an open set of objects
(`TauCeti.PairGroupoid.isLocalBisection_iff`).

## Main definitions

* `TauCeti.IsLocalBisection I J σ U`: `σ` is a local bisection over the open set `U`.
* `TauCeti.bisectionLeftMul σ`: left translation of arrows along `σ`.
* `TauCeti.bisectionInvMap φ U`, `TauCeti.bisectionInv σ U`: the object map and the arrows of
  the inverse of a local bisection.
* `TauCeti.IsLocalBisection.leftMulPartialDiffeomorph`: left translation along a local bisection
  as a partial diffeomorphism of the arrow manifold.

## Main results

* `TauCeti.IsLieGroupoid.exists_isLocalBisection`: every arrow of a Lie groupoid lies on a local
  bisection.
* `TauCeti.exists_isLocalBisection_of_section`: a smooth local section of the source whose target
  map is an injective local diffeomorphism is a local bisection.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.4.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), Section 1.2.
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped Manifold ContDiff

namespace TauCeti

section Definition

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- A **local bisection** of a groupoid `C` with smooth object manifold (model `I`) and smooth
arrow manifold (model `J`) over a set `U` of objects: for every object `x` an arrow
`σ x : x ⟶ φ x` with source `x`, such that `U` is open, the total arrow `x ↦ ⟨x, φ x, σ x⟩` is
smooth on `U`, and its target map `φ` is an injective local diffeomorphism on `U`. In particular
`φ` is a diffeomorphism from `U` onto the open set `φ '' U`
(`TauCeti.IsLocalBisection.isOpen_image`). Only the values of `σ` on `U` matter. -/
structure IsLocalBisection (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {C : Type*} [Quiver C] [TopologicalSpace C] [ChartedSpace H C]
    [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
    {φ : C → C} (σ : ∀ x, x ⟶ φ x) (U : Set C) : Prop where
  /-- The domain of a local bisection is open. -/
  isOpen : IsOpen U
  /-- The arrows of a local bisection depend smoothly on their source. -/
  contMDiffOn : ContMDiffOn I J ∞ (fun x ↦ (⟨x, φ x, σ x⟩ : Quiver.Total C)) U
  /-- The target map of a local bisection is a local diffeomorphism on its domain. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn I I ∞ φ U
  /-- The target map of a local bisection is injective on its domain. -/
  injOn : InjOn φ U

end Definition

/-! ### Left translation along a family of arrows -/

section LeftMul

variable {C : Type*} [Category C]

/-- **Left translation** of arrows along a family of arrows `σ x : x ⟶ φ x`: an arrow `g` is
followed by `σ` at its target, giving `g ≫ σ (t g)`, the geometric product `σ(t(g)) g`. -/
def bisectionLeftMul {φ : C → C} (σ : ∀ x, x ⟶ φ x) (g : Quiver.Total C) : Quiver.Total C :=
  ⟨g.left, φ g.right, g.hom ≫ σ g.right⟩

/-- Left translation along `σ` keeps the source of an arrow and composes it with `σ` at its
target. -/
theorem bisectionLeftMul_def {φ : C → C} (σ : ∀ x, x ⟶ φ x) (g : Quiver.Total C) :
    bisectionLeftMul σ g = ⟨g.left, φ g.right, g.hom ≫ σ g.right⟩ :=
  (rfl)

/-- Left translation preserves sources. -/
@[simp]
theorem bisectionLeftMul_left {φ : C → C} (σ : ∀ x, x ⟶ φ x) (g : Quiver.Total C) :
    (bisectionLeftMul σ g).left = g.left :=
  (rfl)

/-- Left translation along `σ` moves targets by the target map `φ` of `σ`. -/
@[simp]
theorem bisectionLeftMul_right {φ : C → C} (σ : ∀ x, x ⟶ φ x) (g : Quiver.Total C) :
    (bisectionLeftMul σ g).right = φ g.right :=
  (rfl)

/-- Left translation along `σ` composes an arrow with the arrow of `σ` at its target. -/
theorem bisectionLeftMul_eq_comp {φ : C → C} (σ : ∀ x, x ⟶ φ x) (g : Quiver.Total C) :
    bisectionLeftMul σ g = g.comp ⟨g.right, φ g.right, σ g.right⟩ rfl := by
  simp [bisectionLeftMul_def, Quiver.Total.comp_def]

/-- Left translation along the units is the identity. -/
@[simp]
theorem bisectionLeftMul_id (g : Quiver.Total C) :
    bisectionLeftMul (fun x : C ↦ 𝟙 x) g = g := by
  simp [bisectionLeftMul_def]

/-- Left translation along the pointwise product of two families of arrows is the composite of the
two left translations. -/
@[simp]
theorem bisectionLeftMul_comp {φ ψ : C → C} (σ : ∀ x, x ⟶ φ x) (τ : ∀ x, x ⟶ ψ x)
    (g : Quiver.Total C) :
    bisectionLeftMul (fun x ↦ τ x ≫ σ (ψ x)) g = bisectionLeftMul σ (bisectionLeftMul τ g) := by
  simp [bisectionLeftMul_def]

end LeftMul

/-! ### The inverse of a local bisection -/

section Inverse

variable {C : Type*}

open scoped Classical in
/-- The object map of the inverse of a family of arrows `σ x : x ⟶ φ x` over `U`: the inverse of
`φ` on `φ '' U`, and the identity elsewhere. -/
def bisectionInvMap (φ : C → C) (U : Set C) (y : C) : C :=
  haveI : Nonempty C := ⟨y⟩
  if y ∈ φ '' U then invFunOn φ U y else y

/-- On `φ '' U` the inverse object map is the inverse `invFunOn φ U` of `φ` on `U`. -/
theorem bisectionInvMap_of_mem [Nonempty C] {φ : C → C} {U : Set C} {y : C}
    (hy : y ∈ φ '' U) : bisectionInvMap φ U y = invFunOn φ U y := by
  rw [bisectionInvMap, ite_eq_left hy]

/-- Off `φ '' U` the inverse object map is the identity. -/
theorem bisectionInvMap_of_notMem {φ : C → C} {U : Set C} {y : C} (hy : y ∉ φ '' U) :
    bisectionInvMap φ U y = y := by
  rw [bisectionInvMap, ite_eq_right hy]

/-- The inverse object map sends `φ '' U` into `U`. -/
theorem bisectionInvMap_mem {φ : C → C} {U : Set C} {y : C} (hy : y ∈ φ '' U) :
    bisectionInvMap φ U y ∈ U := by
  have : Nonempty C := ⟨y⟩
  rw [bisectionInvMap_of_mem hy]
  exact invFunOn_mem hy

/-- The inverse object map is a right inverse of `φ` on `φ '' U`. -/
theorem apply_bisectionInvMap {φ : C → C} {U : Set C} {y : C} (hy : y ∈ φ '' U) :
    φ (bisectionInvMap φ U y) = y := by
  have : Nonempty C := ⟨y⟩
  rw [bisectionInvMap_of_mem hy]
  exact invFunOn_eq hy

/-- If `φ` is injective on `U`, the inverse object map is a left inverse of `φ` on `U`. -/
theorem _root_.Set.InjOn.leftInvOn_bisectionInvMap {φ : C → C} {U : Set C} (hφ : InjOn φ U) :
    LeftInvOn (bisectionInvMap φ U) φ U := fun x hx ↦ by
  have : Nonempty C := ⟨x⟩
  rw [bisectionInvMap_of_mem (mem_image_of_mem φ hx)]
  exact hφ.leftInvOn_invFunOn hx

variable [Category C] [IsGroupoid C]

open scoped Classical in
/-- The arrows of the inverse of a family of arrows `σ x : x ⟶ φ x` over `U`: at `y ∈ φ '' U`,
the inverse of the arrow of `σ` ending at `y`, read as an arrow with source `y`; the identity
elsewhere. -/
def bisectionInv {φ : C → C} (σ : ∀ x, x ⟶ φ x) (U : Set C) (y : C) :
    y ⟶ bisectionInvMap φ U y :=
  haveI : Nonempty C := ⟨y⟩
  if hy : y ∈ φ '' U then
    Quiver.homOfEq (inv (σ (invFunOn φ U y))) (invFunOn_eq hy)
      (by rw [bisectionInvMap, ite_eq_left hy])
  else Quiver.homOfEq (𝟙 y) rfl (by rw [bisectionInvMap, ite_eq_right hy])

/-- At `y ∈ φ '' U`, the arrow of the inverse of `σ` is the inverse of the arrow of `σ` at the
point `bisectionInvMap φ U y` that `φ` sends to `y`. -/
theorem mk_bisectionInv_of_mem {φ : C → C} (σ : ∀ x, x ⟶ φ x) {U : Set C} {y : C}
    (hy : y ∈ φ '' U) :
    (⟨y, bisectionInvMap φ U y, bisectionInv σ U y⟩ : Quiver.Total C) =
      ⟨φ (bisectionInvMap φ U y), bisectionInvMap φ U y, inv (σ (bisectionInvMap φ U y))⟩ := by
  have : Nonempty C := ⟨y⟩
  rw [bisectionInv, dite_eq_left hy]
  refine (Quiver.Total.mk_homOfEq
    (⟨φ (invFunOn φ U y), invFunOn φ U y, inv (σ (invFunOn φ U y))⟩ : Quiver.Total C) _ _).trans ?_
  rw [bisectionInvMap_of_mem hy]

/-- Off `φ '' U` the arrow of the inverse of `σ` is the identity arrow. -/
theorem mk_bisectionInv_of_notMem {φ : C → C} (σ : ∀ x, x ⟶ φ x) {U : Set C} {y : C}
    (hy : y ∉ φ '' U) :
    (⟨y, bisectionInvMap φ U y, bisectionInv σ U y⟩ : Quiver.Total C) = ⟨y, y, 𝟙 y⟩ := by
  have : Nonempty C := ⟨y⟩
  rw [bisectionInv, dite_eq_right hy]
  exact Quiver.Total.mk_homOfEq (⟨y, y, 𝟙 y⟩ : Quiver.Total C) _ _

/-- At `φ x`, for `x ∈ U` and `φ` injective on `U`, the inverse of `σ` is the inverse arrow
`inv (σ x) : φ x ⟶ x`. -/
theorem mk_bisectionInv {φ : C → C} (σ : ∀ x, x ⟶ φ x) {U : Set C} (hφ : InjOn φ U) {x : C}
    (hx : x ∈ U) :
    (⟨φ x, bisectionInvMap φ U (φ x), bisectionInv σ U (φ x)⟩ : Quiver.Total C) =
      ⟨φ x, x, inv (σ x)⟩ := by
  rw [mk_bisectionInv_of_mem σ (mem_image_of_mem φ hx), hφ.leftInvOn_bisectionInvMap hx]

/-- Left translation along the inverse of `σ` undoes left translation along `σ` on arrows with
target in `U`, when `φ` is injective on `U`. -/
theorem bisectionLeftMul_bisectionInv_bisectionLeftMul {φ : C → C} (σ : ∀ x, x ⟶ φ x)
    {U : Set C} (hφ : InjOn φ U) {g : Quiver.Total C} (hg : g.right ∈ U) :
    bisectionLeftMul (bisectionInv σ U) (bisectionLeftMul σ g) = g := by
  -- `g` is followed by `a = σ (t g)` and then by its inverse `b`.
  let a : Quiver.Total C := ⟨g.right, φ g.right, σ g.right⟩
  let b : Quiver.Total C := ⟨a.right, a.left, inv a.hom⟩
  calc bisectionLeftMul (bisectionInv σ U) (bisectionLeftMul σ g)
      = (g.comp a rfl).comp b (Quiver.Total.comp_right g a rfl) :=
        (bisectionLeftMul_eq_comp _ _).trans
          (Quiver.Total.comp_congr (bisectionLeftMul_eq_comp σ g) (mk_bisectionInv σ hφ hg) _ _)
    _ = g.comp (a.comp b rfl) (Quiver.Total.comp_left a b rfl).symm :=
        Quiver.Total.comp_assoc _ _ _ _ _ _ _
    _ = g :=
        (Quiver.Total.comp_congr rfl (Quiver.Total.comp_inv_self a) _ rfl).trans
          (Quiver.Total.comp_unit g)

/-- Left translation along `σ` undoes left translation along the inverse of `σ` on arrows with
target in `φ '' U`. -/
theorem bisectionLeftMul_bisectionLeftMul_bisectionInv {φ : C → C} (σ : ∀ x, x ⟶ φ x)
    {U : Set C} {g : Quiver.Total C} (hg : g.right ∈ φ '' U) :
    bisectionLeftMul σ (bisectionLeftMul (bisectionInv σ U) g) = g := by
  -- `g` is followed by the inverse `b` of `a = σ (bisectionInvMap φ U (t g))` and then by `a`.
  let a : Quiver.Total C :=
    ⟨bisectionInvMap φ U g.right, φ (bisectionInvMap φ U g.right), σ (bisectionInvMap φ U g.right)⟩
  let b : Quiver.Total C := ⟨a.right, a.left, inv a.hom⟩
  have hga : g.right = a.right := (apply_bisectionInvMap hg).symm
  calc bisectionLeftMul σ (bisectionLeftMul (bisectionInv σ U) g)
      = (g.comp b hga).comp a (Quiver.Total.comp_right g b hga) :=
        (bisectionLeftMul_eq_comp σ _).trans
          (Quiver.Total.comp_congr ((bisectionLeftMul_eq_comp _ g).trans
            (Quiver.Total.comp_congr rfl (mk_bisectionInv_of_mem σ hg) _ _)) rfl _ _)
    _ = g.comp (b.comp a rfl) (hga.trans (Quiver.Total.comp_left b a rfl).symm) :=
        Quiver.Total.comp_assoc _ _ _ _ _ _ _
    _ = g.comp ⟨g.right, g.right, 𝟙 g.right⟩ rfl :=
        Quiver.Total.comp_congr rfl ((Quiver.Total.inv_comp_self a).trans
          (by rw [← hga] : (⟨a.right, a.right, 𝟙 a.right⟩ : Quiver.Total C) = _)) _ _
    _ = g := Quiver.Total.comp_unit g

end Inverse

/-! ### Local bisections of a Lie groupoid -/

namespace IsLocalBisection

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {C : Type*} [Quiver C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  {φ : C → C} {σ : ∀ x, x ⟶ φ x} {U : Set C}

/-- The target map of a local bisection sends its domain onto an open set. -/
theorem isOpen_image (h : IsLocalBisection I J σ U) : IsOpen (φ '' U) :=
  h.isLocalDiffeomorphOn.isLocalHomeomorphOn.isOpen_image h.isOpen

/-- A local bisection restricts to every open subset of its domain. -/
theorem mono (h : IsLocalBisection I J σ U) {V : Set C} (hV : IsOpen V) (hVU : V ⊆ U) :
    IsLocalBisection I J σ V where
  isOpen := hV
  contMDiffOn := h.contMDiffOn.mono hVU
  isLocalDiffeomorphOn x := h.isLocalDiffeomorphOn ⟨x, hVU x.property⟩
  injOn := h.injOn.mono hVU

end IsLocalBisection

section OfSection

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {C : Type*} [CategoryStruct C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]

/-- A smooth local section `β` of the source map over an open set `U` of objects, whose target map
`x ↦ t(β x)` is an injective local diffeomorphism on `U`, is a local bisection: its arrows,
typed by their targets as `σ x : x ⟶ φ x`, are the total arrows `β x` on `U`. -/
theorem exists_isLocalBisection_of_section {β : C → Quiver.Total C} {U : Set C} (hU : IsOpen U)
    (hβ : ContMDiffOn I J ∞ β U) (hleft : ∀ x ∈ U, (β x).left = x)
    (hright : IsLocalDiffeomorphOn I I ∞ (fun x ↦ (β x).right) U)
    (hinj : InjOn (fun x ↦ (β x).right) U) :
    ∃ (φ : C → C) (σ : ∀ x, x ⟶ φ x), IsLocalBisection I J σ U ∧
      ∀ x ∈ U, (⟨x, φ x, σ x⟩ : Quiver.Total C) = β x := by
  classical
  -- Off `U`, where `β x` need not have source `x`, use the unit at `x` instead.
  let τ : C → Quiver.Total C := fun x ↦ if (β x).left = x then β x else ⟨x, x, 𝟙 x⟩
  have hτ (x : C) : (τ x).left = x := by
    by_cases h : (β x).left = x <;> simp [τ, h]
  have hτU : EqOn τ β U := fun x hx ↦ ite_eq_left_iff.2 fun h ↦ absurd (hleft x hx) h
  have hmk : ∀ x ∈ U,
      (⟨x, (τ x).right, Quiver.homOfEq (τ x).hom (hτ x) rfl⟩ : Quiver.Total C) = β x :=
    fun x hx ↦ (Quiver.Total.mk_homOfEq _ _ _).trans (hτU hx)
  have hright' : EqOn (fun x ↦ (τ x).right) (fun x ↦ (β x).right) U := fun x hx ↦
    congrArg Quiver.Total.right (hτU hx)
  refine ⟨fun x ↦ (τ x).right, fun x ↦ Quiver.homOfEq (τ x).hom (hτ x) rfl,
    ⟨hU, hβ.congr hmk, fun x ↦ ?_, hinj.congr hright'.symm⟩, hmk⟩
  exact (hright x).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds x.property) hright')

end OfSection

section LieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

variable (I J C) in
/-- The units of a Lie groupoid form a local bisection over all objects. -/
theorem isLocalBisection_id : IsLocalBisection I J (fun x : C ↦ 𝟙 x) univ where
  isOpen := isOpen_univ
  contMDiffOn := (IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)).contMDiffOn
  isLocalDiffeomorphOn x := (Diffeomorph.refl I C ∞).isLocalDiffeomorph x
  injOn := injOn_id univ

variable (I J) in
/-- **Every arrow of a Lie groupoid lies on a local bisection.** For every arrow `g` there is a
local bisection `σ` over an open neighbourhood `U` of its source whose arrow at the source of `g`
is `g`. -/
theorem IsLieGroupoid.exists_isLocalBisection (g : Quiver.Total C) :
    ∃ (φ : C → C) (σ : ∀ x, x ⟶ φ x) (U : Set C), IsLocalBisection I J σ U ∧ g.left ∈ U ∧
      (⟨g.left, φ g.left, σ g.left⟩ : Quiver.Total C) = g := by
  -- A local section of the source through `g` along which the target is a local
  -- diffeomorphism: a slice through `g` transverse to both `ker ds_g` and `ker dt_g`.
  obtain ⟨β, U, hU, hgU, hβg, hβ, hleft, hright, hinj⟩ :=
    exists_contMDiffOn_section_isLocalDiffeomorphOn_comp (by simp) isOpen_univ
      (IsLieGroupoid.contMDiff_source I J C).contMDiffOn
      (IsLieGroupoid.contMDiff_target I J C).contMDiffOn (mem_univ g)
      (IsLieGroupoid.surjective_mfderiv_source I J C g)
      (IsLieGroupoid.surjective_mfderiv_target I J C g)
  obtain ⟨φ, σ, hσ, hσβ⟩ := exists_isLocalBisection_of_section hU hβ hleft hright hinj
  exact ⟨φ, σ, U, hσ, hgU, (hσβ _ hgU).trans hβg⟩

namespace IsLocalBisection

variable {φ ψ : C → C} {σ : ∀ x, x ⟶ φ x} {τ : ∀ x, x ⟶ ψ x} {U V : Set C}

/-- The pointwise product of two local bisections, `x ↦ τ x ≫ σ (ψ x)` (the geometric product
`σ(ψ(x)) τ(x)`), is a local bisection over the set of objects where it is defined. Its target map
is `φ ∘ ψ`. -/
theorem comp (hσ : IsLocalBisection I J σ U) (hτ : IsLocalBisection I J τ V) :
    IsLocalBisection I J (fun x ↦ τ x ≫ σ (ψ x)) (V ∩ ψ ⁻¹' U) where
  isOpen := hτ.isLocalDiffeomorphOn.contMDiffOn.continuousOn.isOpen_inter_preimage hτ.isOpen
    hσ.isOpen
  contMDiffOn := by
    have hb : ContMDiffOn I J ∞ (fun x ↦ (⟨ψ x, φ (ψ x), σ (ψ x)⟩ : Quiver.Total C))
        (V ∩ ψ ⁻¹' U) :=
      hσ.contMDiffOn.comp (hτ.isLocalDiffeomorphOn.contMDiffOn.mono inter_subset_left)
        fun _ hx ↦ hx.2
    exact ((hτ.contMDiffOn.mono inter_subset_left).totalComp I J C le_rfl hb
      fun _ ↦ rfl).congr fun x _ ↦ (Quiver.Total.mk_comp_mk (τ x) (σ (ψ x))).symm
  isLocalDiffeomorphOn x :=
    IsLocalDiffeomorphAt.comp (hf := hτ.isLocalDiffeomorphOn ⟨x, x.property.1⟩)
      (hg := hσ.isLocalDiffeomorphOn ⟨ψ x, x.property.2⟩)
  injOn := hσ.injOn.comp (hτ.injOn.mono inter_subset_left) fun _ hx ↦ hx.2

/-- The inverse of a local bisection `σ` over `U` with target map `φ` is a local bisection over
`φ '' U`: its arrow at `φ x` is `inv (σ x)` (`TauCeti.mk_bisectionInv`). -/
theorem inv (h : IsLocalBisection I J σ U) : IsLocalBisection I J (bisectionInv σ U) (φ '' U) where
  isOpen := h.isOpen_image
  contMDiffOn y hy := by
    have : Nonempty C := ⟨y⟩
    -- On `φ '' U` the inverse arrows are the inverses of the arrows of `σ` at `invFunOn φ U`.
    refine (((IsLieGroupoid.contMDiff_inverse (I := I) (J := J) (C := C)).comp_contMDiffOn
      (h.contMDiffOn.comp (h.isLocalDiffeomorphOn.contMDiffOn_invFunOn h.isOpen h.injOn)
        fun _ hz ↦ invFunOn_mem hz)).congr fun z hz ↦ ?_) y hy
    rw [mk_bisectionInv_of_mem σ hz, bisectionInvMap_of_mem hz]
    rfl
  isLocalDiffeomorphOn y := by
    have : Nonempty C := ⟨y⟩
    -- On `φ '' U` the target map is the inverse of `φ` as a partial diffeomorphism.
    let Φ := h.isLocalDiffeomorphOn.partialDiffeomorphOfInjOn h.isOpen h.injOn
    exact (Φ.symm.isLocalDiffeomorphAt _ _ _ (by simp [Φ])).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen_image.mem_nhds y.property)
        fun _ hz ↦ (bisectionInvMap_of_mem hz).trans
          (IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_symm_apply ..).symm)
  injOn y hy := by
    have : Nonempty C := ⟨y⟩
    exact (Function.invFunOn_injOn_image φ U).congr (fun z hz ↦ (bisectionInvMap_of_mem hz).symm)
      hy

/-- Left translation along a local bisection over `U` is smooth on the arrows with target in
`U`. -/
theorem contMDiffOn_bisectionLeftMul (h : IsLocalBisection I J σ U) :
    ContMDiffOn J J ∞ (bisectionLeftMul σ) (Quiver.Total.right ⁻¹' U) := by
  have hb : ContMDiffOn J J ∞
      (fun g : Quiver.Total C ↦ (⟨g.right, φ g.right, σ g.right⟩ : Quiver.Total C))
      (Quiver.Total.right ⁻¹' U) :=
    h.contMDiffOn.comp (IsLieGroupoid.contMDiff_target I J C).contMDiffOn (mapsTo_preimage _ _)
  exact (contMDiffOn_id.totalComp I J C le_rfl hb fun _ ↦ rfl).congr fun g _ ↦
    bisectionLeftMul_eq_comp σ g

/-- **Left translation along a local bisection** `σ` over `U` with target map `φ`, as a partial
diffeomorphism of the arrow manifold from the arrows with target in `U` onto the arrows with
target in `φ '' U`. Its inverse is left translation along the inverse bisection. -/
def leftMulPartialDiffeomorph (h : IsLocalBisection I J σ U) :
    PartialDiffeomorph J J (Quiver.Total C) (Quiver.Total C) ∞ where
  toFun := bisectionLeftMul σ
  invFun := bisectionLeftMul (bisectionInv σ U)
  source := Quiver.Total.right ⁻¹' U
  target := Quiver.Total.right ⁻¹' (φ '' U)
  map_source' _ hg := mem_image_of_mem φ hg
  map_target' _ hg := bisectionInvMap_mem hg
  left_inv' _ hg := bisectionLeftMul_bisectionInv_bisectionLeftMul σ h.injOn hg
  right_inv' _ hg := bisectionLeftMul_bisectionLeftMul_bisectionInv σ hg
  open_source := h.isOpen.preimage (IsLieGroupoid.contMDiff_target I J C).continuous
  open_target := h.isOpen_image.preimage (IsLieGroupoid.contMDiff_target I J C).continuous
  contMDiffOn_toFun := h.contMDiffOn_bisectionLeftMul
  contMDiffOn_invFun := h.inv.contMDiffOn_bisectionLeftMul

@[simp]
theorem leftMulPartialDiffeomorph_source (h : IsLocalBisection I J σ U) :
    h.leftMulPartialDiffeomorph.source = Quiver.Total.right ⁻¹' U :=
  (rfl)

@[simp]
theorem leftMulPartialDiffeomorph_target (h : IsLocalBisection I J σ U) :
    h.leftMulPartialDiffeomorph.target = Quiver.Total.right ⁻¹' (φ '' U) :=
  (rfl)

@[simp]
theorem coe_leftMulPartialDiffeomorph (h : IsLocalBisection I J σ U) :
    ⇑h.leftMulPartialDiffeomorph = bisectionLeftMul σ :=
  (rfl)

@[simp]
theorem coe_leftMulPartialDiffeomorph_symm (h : IsLocalBisection I J σ U) :
    ⇑h.leftMulPartialDiffeomorph.toPartialEquiv.symm = bisectionLeftMul (bisectionInv σ U) :=
  (rfl)

/-- Left translation along a local bisection over `U` is a local diffeomorphism of the arrow
manifold on the arrows with target in `U`. -/
theorem isLocalDiffeomorphOn_bisectionLeftMul (h : IsLocalBisection I J σ U) :
    IsLocalDiffeomorphOn J J ∞ (bisectionLeftMul σ) (Quiver.Total.right ⁻¹' U) := fun g ↦
  h.leftMulPartialDiffeomorph.isLocalDiffeomorphAt _ _ _ g.property

end IsLocalBisection

end LieGroupoid

/-! ### Local bisections of the pair groupoid -/

namespace PairGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In the pair groupoid of `M` there is exactly one arrow between any two objects, so a family of
arrows `σ x : x ⟶ φ x` is a local bisection over `U` exactly when `U` is open and `φ` is an
injective local diffeomorphism on `U`. -/
theorem isLocalBisection_iff {φ : Codiscrete M → Codiscrete M} (σ : ∀ x, x ⟶ φ x)
    {U : Set (Codiscrete M)} :
    IsLocalBisection I (I.prod I) σ U ↔
      IsOpen U ∧ IsLocalDiffeomorphOn I I ∞ φ U ∧ InjOn φ U := by
  refine ⟨fun h ↦ ⟨h.isOpen, h.isLocalDiffeomorphOn, h.injOn⟩,
    fun ⟨hU, hφ, hinj⟩ ↦ ⟨hU, ?_, hφ, hinj⟩⟩
  -- In `(target, source)` coordinates the arrows of `σ` are `x ↦ (φ x, x)`.
  rw [← (arrowDiffeomorph I ∞ M).contMDiffOn_diffeomorph_comp_iff le_rfl]
  exact (((objectDiffeomorph I ∞ M).contMDiff.comp_contMDiffOn hφ.contMDiffOn).prodMk
    (objectDiffeomorph I ∞ M).contMDiff.contMDiffOn).congr fun x _ ↦ by simp

end PairGroupoid

end TauCeti
