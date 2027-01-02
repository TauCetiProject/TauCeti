/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Pullbacks of C⋆-algebras

For `⋆`-homomorphisms `φ : A →⋆ₙₐ[ℂ] C` and `ψ : B →⋆ₙₐ[ℂ] C` of complex C⋆-algebras, the pullback
`TauCeti.CStarPullback φ ψ` is the closed `⋆`-subalgebra `{(a, b) ∈ A × B | φ a = ψ b}` of the
product, with the supremum norm `‖(a, b)‖ = max ‖a‖ ‖b‖`. It is the C⋆-algebra underlying mapping
cones (where `B` is the cone of `C` and `ψ : B → C` is evaluation at `1`) and the pullback
Mayer–Vietoris sequence of operator `K`-theory.

The carrier, `lift`, `map` and the kernel identification generalize, from evaluation at `1` on the
cone to an arbitrary second leg, the mapping-cone construction of the Tau Ceti contributors in
https://github.com/TauCetiProject/TauCeti/pull/41355 (paths, cones, suspensions, mapping cones and
homotopies of C⋆-algebras).

## Main declarations

* `TauCeti.CStarPullback`: the pullback C⋆-algebra, with coordinates `fst`, `snd`, the defining
  equation `CStarPullback.condition`, projections `CStarPullback.fstHom`, `sndHom`, and its
  C⋆-algebra order.
* `TauCeti.CStarPullback.lift`, `lift_unique`, `hom_ext`: the universal property of the pullback
  among non-unital `⋆`-algebras over `ℂ`.
* `TauCeti.CStarPullback.map`, `map_id`, `map_comp`: functoriality for commuting diagrams.
* `TauCeti.CStarPullback.swap`: the `⋆`-isomorphism exchanging the two legs.
* `TauCeti.CStarPullback.inl`, `inl_injective`, `exact_inl_sndHom`, `map_comp_inl`: the map
  `a ↦ (ι a, 0)` for `ι : D → A` with `φ ∘ ι = 0`; when `ι` is the inclusion of the kernel of `φ`,
  its image is the kernel of the second projection.
* `TauCeti.CStarPullback.inr`, `mem_range_inr_iff`, `equivKerFstHom`: the kernel of the first
  projection is `ker ψ`, embedded by `b ↦ (0, b)`.
* `TauCeti.CStarPullback.fstHom_surjective`, `quotientKerFstHomEquiv`: when `ψ` is surjective, the
  first projection is surjective, which gives the extension `0 → ker ψ → A ×_C B → A → 0`.
* `TauCeti.CStarPullback.kerProd`, `kerProd_injective`, `exact_kerProd`: the inclusion of
  `ker φ × ker ψ`, whose image is the kernel of `A ×_C B → C`.
-/

public section

noncomputable section

open scoped CStarAlgebra

namespace NonUnitalStarAlgHom

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
  [NonUnitalNonAssocSemiring C] [Module R C] [Star C]

/-- The `⋆`-subalgebra `{(a, b) ∈ A × B | φ a = ψ b}` underlying the pullback of
`φ : A →⋆ₙₐ[R] C` and `ψ : B →⋆ₙₐ[R] C`. -/
def pullbackSubalgebra (φ : A →⋆ₙₐ[R] C) (ψ : B →⋆ₙₐ[R] C) :
    NonUnitalStarSubalgebra R (A × B) :=
  equalizer (φ.comp (fst R A B)) (ψ.comp (snd R A B))

@[simp]
theorem mem_pullbackSubalgebra (φ : A →⋆ₙₐ[R] C) (ψ : B →⋆ₙₐ[R] C) (p : A × B) :
    p ∈ pullbackSubalgebra φ ψ ↔ φ p.1 = ψ p.2 := Iff.rfl

/-- The pullback `⋆`-subalgebra of continuous maps into a Hausdorff space is closed. -/
theorem isClosed_pullbackSubalgebra [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space C] {φ : A →⋆ₙₐ[R] C} {ψ : B →⋆ₙₐ[R] C} (hφ : Continuous φ)
    (hψ : Continuous ψ) : IsClosed (pullbackSubalgebra φ ψ : Set (A × B)) :=
  isClosed_eq (hφ.comp continuous_fst) (hψ.comp continuous_snd)

end NonUnitalStarAlgHom

namespace TauCeti

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The pullback C⋆-algebra `{(a, b) ∈ A × B | φ a = ψ b}` of `φ : A →⋆ₙₐ[ℂ] C` and
`ψ : B →⋆ₙₐ[ℂ] C`. -/
@[expose] def CStarPullback (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) : Type _ :=
  NonUnitalStarAlgHom.pullbackSubalgebra φ ψ

namespace CStarPullback

instance instNonUnitalCStarAlgebra (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    NonUnitalCStarAlgebra (CStarPullback φ ψ) :=
  haveI := NonUnitalStarAlgHom.isClosed_pullbackSubalgebra (map_continuous φ) (map_continuous ψ)
  inferInstanceAs (NonUnitalCStarAlgebra (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

instance instNonUnitalCommCStarAlgebra {A B C : Type*} [NonUnitalCommCStarAlgebra A]
    [NonUnitalCommCStarAlgebra B] [NonUnitalCommCStarAlgebra C] (φ : A →⋆ₙₐ[ℂ] C)
    (ψ : B →⋆ₙₐ[ℂ] C) : NonUnitalCommCStarAlgebra (CStarPullback φ ψ) :=
  haveI := NonUnitalStarAlgHom.isClosed_pullbackSubalgebra (map_continuous φ) (map_continuous ψ)
  inferInstanceAs (NonUnitalCommCStarAlgebra (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

/-- The C⋆-algebra order on `CStarPullback φ ψ`: an element is nonnegative if and only if it is
self-adjoint with nonnegative spectrum, equivalently of the form `star x * x`. -/
instance instPartialOrder (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    PartialOrder (CStarPullback φ ψ) :=
  CStarAlgebra.spectralOrder _

/-- `CStarPullback φ ψ` is a star-ordered ring for its C⋆-algebra order. -/
instance instStarOrderedRing (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) :
    StarOrderedRing (CStarPullback φ ψ) :=
  CStarAlgebra.spectralOrderedRing _

section Basic

variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

/-- The first coordinate of an element of the pullback. -/
def fst (x : CStarPullback φ ψ) : A := x.val.1

/-- The second coordinate of an element of the pullback. -/
def snd (x : CStarPullback φ ψ) : B := x.val.2

/-- The defining equation `φ x.fst = ψ x.snd` of the pullback. -/
theorem condition (x : CStarPullback φ ψ) : φ x.fst = ψ x.snd := x.property

@[ext]
theorem ext {x y : CStarPullback φ ψ} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

variable (φ ψ) in
/-- The element `(a, b)` of the pullback, for `φ a = ψ b`. -/
def mk (a : A) (b : B) (h : φ a = ψ b) : CStarPullback φ ψ := ⟨(a, b), h⟩

@[simp] theorem fst_mk (a : A) (b : B) (h : φ a = ψ b) : (mk φ ψ a b h).fst = a := (rfl)

@[simp] theorem snd_mk (a : A) (b : B) (h : φ a = ψ b) : (mk φ ψ a b h).snd = b := (rfl)

@[simp] theorem mk_fst_snd (x : CStarPullback φ ψ) : mk φ ψ x.fst x.snd x.condition = x := (rfl)

@[simp] theorem fst_zero : (0 : CStarPullback φ ψ).fst = 0 := (rfl)
@[simp] theorem snd_zero : (0 : CStarPullback φ ψ).snd = 0 := (rfl)
@[simp] theorem fst_add (x y : CStarPullback φ ψ) : (x + y).fst = x.fst + y.fst := (rfl)
@[simp] theorem snd_add (x y : CStarPullback φ ψ) : (x + y).snd = x.snd + y.snd := (rfl)
@[simp] theorem fst_neg (x : CStarPullback φ ψ) : (-x).fst = -x.fst := (rfl)
@[simp] theorem snd_neg (x : CStarPullback φ ψ) : (-x).snd = -x.snd := (rfl)
@[simp] theorem fst_sub (x y : CStarPullback φ ψ) : (x - y).fst = x.fst - y.fst := (rfl)
@[simp] theorem snd_sub (x y : CStarPullback φ ψ) : (x - y).snd = x.snd - y.snd := (rfl)
@[simp] theorem fst_mul (x y : CStarPullback φ ψ) : (x * y).fst = x.fst * y.fst := (rfl)
@[simp] theorem snd_mul (x y : CStarPullback φ ψ) : (x * y).snd = x.snd * y.snd := (rfl)
@[simp] theorem fst_smul (c : ℂ) (x : CStarPullback φ ψ) : (c • x).fst = c • x.fst := (rfl)
@[simp] theorem snd_smul (c : ℂ) (x : CStarPullback φ ψ) : (c • x).snd = c • x.snd := (rfl)
@[simp] theorem fst_star (x : CStarPullback φ ψ) : (star x).fst = star x.fst := (rfl)
@[simp] theorem snd_star (x : CStarPullback φ ψ) : (star x).snd = star x.snd := (rfl)

/-- The norm of the pullback is the supremum norm of the two coordinates. -/
theorem norm_eq (x : CStarPullback φ ψ) : ‖x‖ = max ‖x.fst‖ ‖x.snd‖ := Prod.norm_def _

theorem continuous_fst : Continuous (fst : CStarPullback φ ψ → A) :=
  _root_.continuous_fst.comp continuous_subtypeVal

theorem continuous_snd : Continuous (snd : CStarPullback φ ψ → B) :=
  _root_.continuous_snd.comp continuous_subtypeVal

/-- A map into the pullback is continuous if and only if both coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → CStarPullback φ ψ} :
    Continuous g ↔ Continuous (fun x => (g x).fst) ∧ Continuous (fun x => (g x).snd) :=
  Topology.IsInducing.subtypeVal.continuous_iff.trans continuous_prodMk

variable (φ ψ)

/-- The first projection `A ×_C B →⋆ₙₐ[ℂ] A`. -/
def fstHom : CStarPullback φ ψ →⋆ₙₐ[ℂ] A :=
  (NonUnitalStarAlgHom.fst ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

/-- The second projection `A ×_C B →⋆ₙₐ[ℂ] B`. -/
def sndHom : CStarPullback φ ψ →⋆ₙₐ[ℂ] B :=
  (NonUnitalStarAlgHom.snd ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ))

@[simp] theorem fstHom_apply (x : CStarPullback φ ψ) : fstHom φ ψ x = x.fst := (rfl)

@[simp] theorem sndHom_apply (x : CStarPullback φ ψ) : sndHom φ ψ x = x.snd := (rfl)

/-- The pullback square commutes: `φ ∘ fstHom = ψ ∘ sndHom`. -/
theorem comp_fstHom_eq : φ.comp (fstHom φ ψ) = ψ.comp (sndHom φ ψ) :=
  NonUnitalStarAlgHom.ext condition

variable {φ ψ} in
@[simp] theorem fst_sum {ι : Type*} (s : Finset ι) (f : ι → CStarPullback φ ψ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (fstHom φ ψ) f s

variable {φ ψ} in
@[simp] theorem snd_sum {ι : Type*} (s : Finset ι) (f : ι → CStarPullback φ ψ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (sndHom φ ψ) f s

end Basic

section Lift

variable {D : Type*} [NonUnitalNonAssocSemiring D] [Module ℂ D] [Star D]
variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

variable (φ ψ) in
/-- The universal property of the pullback: `⋆`-homomorphisms `α : D →⋆ₙₐ[ℂ] A` and
`β : D →⋆ₙₐ[ℂ] B` with `φ ∘ α = ψ ∘ β` factor through `CStarPullback φ ψ`. -/
def lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β) :
    D →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  (α.prod β).codRestrict (NonUnitalStarAlgHom.pullbackSubalgebra φ ψ) (DFunLike.congr_fun h)

@[simp] theorem fst_lift_apply (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β)
    (d : D) : (lift φ ψ α β h d).fst = α d := (rfl)

@[simp] theorem snd_lift_apply (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B) (h : φ.comp α = ψ.comp β)
    (d : D) : (lift φ ψ α β h d).snd = β d := (rfl)

@[simp] theorem fstHom_comp_lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B)
    (h : φ.comp α = ψ.comp β) : (fstHom φ ψ).comp (lift φ ψ α β h) = α := (rfl)

@[simp] theorem sndHom_comp_lift (α : D →⋆ₙₐ[ℂ] A) (β : D →⋆ₙₐ[ℂ] B)
    (h : φ.comp α = ψ.comp β) : (sndHom φ ψ).comp (lift φ ψ α β h) = β := (rfl)

/-- Two `⋆`-homomorphisms into the pullback agreeing after both projections are equal. -/
theorem hom_ext {f g : D →⋆ₙₐ[ℂ] CStarPullback φ ψ}
    (h₁ : (fstHom φ ψ).comp f = (fstHom φ ψ).comp g)
    (h₂ : (sndHom φ ψ).comp f = (sndHom φ ψ).comp g) : f = g :=
  NonUnitalStarAlgHom.ext fun d => ext (DFunLike.congr_fun h₁ d) (DFunLike.congr_fun h₂ d)

/-- Uniqueness in the universal property: a `⋆`-homomorphism with projections `α` and `β` is
`lift φ ψ α β h`. -/
theorem lift_unique {α : D →⋆ₙₐ[ℂ] A} {β : D →⋆ₙₐ[ℂ] B} (h : φ.comp α = ψ.comp β)
    {f : D →⋆ₙₐ[ℂ] CStarPullback φ ψ} (h₁ : (fstHom φ ψ).comp f = α)
    (h₂ : (sndHom φ ψ).comp f = β) : f = lift φ ψ α β h :=
  hom_ext h₁ h₂

@[simp] theorem lift_fstHom_sndHom :
    lift φ ψ (fstHom φ ψ) (sndHom φ ψ) (comp_fstHom_eq φ ψ) = .id ℂ (CStarPullback φ ψ) := (rfl)

end Lift

section Map

variable {A' B' C' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra C']
variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C} {φ' : A' →⋆ₙₐ[ℂ] C'} {ψ' : B' →⋆ₙₐ[ℂ] C'}

/-- The `⋆`-homomorphism of pullbacks induced by `α : A → A'` and `β : B → B'` over
`γ : C → C'`, when `φ' ∘ α = γ ∘ φ` and `ψ' ∘ β = γ ∘ ψ`. -/
def map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    CStarPullback φ ψ →⋆ₙₐ[ℂ] CStarPullback φ' ψ' :=
  lift φ' ψ' (α.comp (fstHom φ ψ)) (β.comp (sndHom φ ψ)) <| NonUnitalStarAlgHom.ext fun x =>
    (DFunLike.congr_fun hφ x.fst).trans <|
      (congrArg γ x.condition).trans (DFunLike.congr_fun hψ x.snd).symm

@[simp] theorem fst_map_apply (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) (x : CStarPullback φ ψ) :
    (map α β γ hφ hψ x).fst = α x.fst := (rfl)

@[simp] theorem snd_map_apply (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) (x : CStarPullback φ ψ) :
    (map α β γ hφ hψ x).snd = β x.snd := (rfl)

@[simp] theorem fstHom_comp_map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    (fstHom φ' ψ').comp (map α β γ hφ hψ) = α.comp (fstHom φ ψ) := (rfl)

@[simp] theorem sndHom_comp_map (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    (sndHom φ' ψ').comp (map α β γ hφ hψ) = β.comp (sndHom φ ψ) := (rfl)

@[simp] theorem map_id :
    map (φ := φ) (ψ := ψ) (.id ℂ A) (.id ℂ B) (.id ℂ C) rfl rfl = .id ℂ (CStarPullback φ ψ) :=
  (rfl)

theorem map_comp {A'' B'' C'' : Type*} [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra B'']
    [NonUnitalCStarAlgebra C''] {φ'' : A'' →⋆ₙₐ[ℂ] C''} {ψ'' : B'' →⋆ₙₐ[ℂ] C''}
    (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C')
    (α' : A' →⋆ₙₐ[ℂ] A'') (β' : B' →⋆ₙₐ[ℂ] B'') (γ' : C' →⋆ₙₐ[ℂ] C'')
    (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ)
    (hφ' : φ''.comp α' = γ'.comp φ') (hψ' : ψ''.comp β' = γ'.comp ψ') :
    map (α'.comp α) (β'.comp β) (γ'.comp γ)
        (NonUnitalStarAlgHom.ext fun a =>
          (DFunLike.congr_fun hφ' (α a)).trans (congrArg γ' (DFunLike.congr_fun hφ a)))
        (NonUnitalStarAlgHom.ext fun b =>
          (DFunLike.congr_fun hψ' (β b)).trans (congrArg γ' (DFunLike.congr_fun hψ b))) =
      (map α' β' γ' hφ' hψ').comp (map α β γ hφ hψ) :=
  (rfl)

end Map

section Swap

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)

/-- Exchanging the two legs identifies `A ×_C B` with `B ×_C A`. -/
def swap : CStarPullback φ ψ ≃⋆ₐ[ℂ] CStarPullback ψ φ where
  toFun x := mk ψ φ x.snd x.fst x.condition.symm
  invFun x := mk φ ψ x.snd x.fst x.condition.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem fst_swap_apply (x : CStarPullback φ ψ) : (swap φ ψ x).fst = x.snd := (rfl)

@[simp] theorem snd_swap_apply (x : CStarPullback φ ψ) : (swap φ ψ x).snd = x.fst := (rfl)

@[simp] theorem swap_symm : (swap φ ψ).symm = swap ψ φ := (rfl)

@[simp] theorem fstHom_comp_swap :
    (fstHom ψ φ).comp (swap φ ψ).toNonUnitalStarAlgHom = sndHom φ ψ := (rfl)

@[simp] theorem sndHom_comp_swap :
    (sndHom ψ φ).comp (swap φ ψ).toNonUnitalStarAlgHom = fstHom φ ψ := (rfl)

end Swap

section Inl

variable {D : Type*} [NonUnitalNonAssocSemiring D] [Module ℂ D] [StarAddMonoid D]
variable {φ : A →⋆ₙₐ[ℂ] C} (ψ : B →⋆ₙₐ[ℂ] C) (ι : D →⋆ₙₐ[ℂ] A) (h : φ.comp ι = 0)

/-- The `⋆`-homomorphism `a ↦ (ι a, 0)` into the pullback of `φ` and `ψ` given by a
`⋆`-homomorphism `ι : D →⋆ₙₐ[ℂ] A` with `φ ∘ ι = 0`, for instance the inclusion of the kernel of
`φ`. -/
def inl : D →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  lift φ ψ ι 0 (h.trans (NonUnitalStarAlgHom.ext fun _ ↦ by simp))

@[simp] theorem fst_inl_apply (a : D) : (inl ψ ι h a).fst = ι a := by simp [inl]

@[simp] theorem snd_inl_apply (a : D) : (inl ψ ι h a).snd = 0 := by simp [inl]

@[simp] theorem fstHom_comp_inl : (fstHom φ ψ).comp (inl ψ ι h) = ι :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

@[simp] theorem sndHom_comp_inl : (sndHom φ ψ).comp (inl ψ ι h) = 0 :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

variable {ι} in
theorem inl_injective (hι : Function.Injective ι) : Function.Injective (inl ψ ι h) :=
  fun _ _ hab ↦ hι (by simpa using congrArg fst hab)

variable {ι} in
/-- If `ι` has image the kernel of `φ`, the image of `inl` is the kernel of the second
projection. -/
theorem exact_inl_sndHom (hι : Function.Exact ι φ) :
    Function.Exact (inl ψ ι h) (sndHom φ ψ) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hι x.fst).1 (by rw [x.condition, ← sndHom_apply, hx, map_zero])
    exact ⟨a, ext (by simpa using ha) (by simpa using hx.symm)⟩
  · rintro ⟨a, rfl⟩
    simp

/-- Naturality of `inl` for a morphism `(α, β, γ)` of pullback diagrams and a commuting square
`α ∘ ι = ι' ∘ δ`. -/
theorem map_comp_inl {A' B' C' D' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
    [NonUnitalCStarAlgebra C'] [NonUnitalNonAssocSemiring D'] [Module ℂ D'] [StarAddMonoid D']
    {φ' : A' →⋆ₙₐ[ℂ] C'} {ψ' : B' →⋆ₙₐ[ℂ] C'} (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B')
    (γ : C →⋆ₙₐ[ℂ] C') (hφ : φ'.comp α = γ.comp φ) (hψ : ψ'.comp β = γ.comp ψ)
    {ι' : D' →⋆ₙₐ[ℂ] A'} (h' : φ'.comp ι' = 0) {δ : D →⋆ₙₐ[ℂ] D'} (hδ : α.comp ι = ι'.comp δ) :
    (map α β γ hφ hψ).comp (inl ψ ι h) = (inl ψ' ι' h').comp δ :=
  NonUnitalStarAlgHom.ext fun a ↦
    ext (by simpa using DFunLike.congr_fun hδ a) (by simp)

end Inl

section Extension

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)

/-- The inclusion `b ↦ (0, b)` of `ker ψ` into the pullback. -/
def inr : TwoSidedIdeal.ker ψ →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  lift φ ψ 0 (TwoSidedIdeal.ker ψ).starAlgHom (by ext; simp)

@[simp] theorem fst_inr_apply (b : TwoSidedIdeal.ker ψ) : (inr φ ψ b).fst = 0 := (rfl)

@[simp] theorem snd_inr_apply (b : TwoSidedIdeal.ker ψ) : (inr φ ψ b).snd = b := by
  simp [inr]

@[simp] theorem fstHom_comp_inr : (fstHom φ ψ).comp (inr φ ψ) = 0 := (rfl)

theorem inr_injective : Function.Injective (inr φ ψ) := fun _ _ h =>
  Subtype.ext (by simpa using congrArg snd h)

variable {φ ψ} in
/-- If the first coordinate of an element of the pullback vanishes, its second coordinate lies in
the kernel of `ψ`. -/
theorem apply_snd_eq_zero_of_fst_eq_zero {x : CStarPullback φ ψ} (hx : x.fst = 0) :
    ψ x.snd = 0 := by
  rw [← x.condition, hx, map_zero]

/-- The range of `inr` is the kernel of the first projection. -/
theorem mem_range_inr_iff {x : CStarPullback φ ψ} : x ∈ Set.range (inr φ ψ) ↔ x.fst = 0 :=
  ⟨fun ⟨b, hb⟩ => hb ▸ fst_inr_apply φ ψ b, fun hx =>
    ⟨⟨x.snd, (TwoSidedIdeal.mem_ker ψ).mpr (apply_snd_eq_zero_of_fst_eq_zero hx)⟩,
      ext hx.symm (by simp)⟩⟩

/-- The kernel of the first projection of the pullback is `⋆`-isomorphic to `ker ψ`. -/
def equivKerFstHom : TwoSidedIdeal.ker ψ ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (fstHom φ ψ) where
  toFun b := ⟨inr φ ψ b, (TwoSidedIdeal.mem_ker _).mpr rfl⟩
  invFun x := ⟨(x : CStarPullback φ ψ).snd, (TwoSidedIdeal.mem_ker ψ).mpr <|
    apply_snd_eq_zero_of_fst_eq_zero ((TwoSidedIdeal.mem_ker _).mp x.property)⟩
  left_inv b := Subtype.ext (by simp)
  right_inv x := Subtype.ext <| ext ((TwoSidedIdeal.mem_ker _).mp x.property).symm (by simp)
  map_mul' b₁ b₂ := Subtype.ext (map_mul (inr φ ψ) b₁ b₂)
  map_add' b₁ b₂ := Subtype.ext (map_add (inr φ ψ) b₁ b₂)
  map_smul' c b := Subtype.ext (map_smul (inr φ ψ) c b)
  map_star' b := Subtype.ext (map_star (inr φ ψ) b)

@[simp] theorem coe_equivKerFstHom_apply (b : TwoSidedIdeal.ker ψ) :
    (equivKerFstHom φ ψ b : CStarPullback φ ψ) = inr φ ψ b := (rfl)

@[simp] theorem coe_equivKerFstHom_symm_apply (x : TwoSidedIdeal.ker (fstHom φ ψ)) :
    ((equivKerFstHom φ ψ).symm x : B) = (x : CStarPullback φ ψ).snd := (rfl)

/-- The inclusion `(a, b) ↦ (a, b)` of `ker φ × ker ψ` into the pullback. -/
def kerProd : TwoSidedIdeal.ker φ × TwoSidedIdeal.ker ψ →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  lift φ ψ ((TwoSidedIdeal.ker φ).starAlgHom.comp (NonUnitalStarAlgHom.fst ℂ _ _))
    ((TwoSidedIdeal.ker ψ).starAlgHom.comp (NonUnitalStarAlgHom.snd ℂ _ _)) <|
    NonUnitalStarAlgHom.ext fun x ↦ by
      simp [(TwoSidedIdeal.mem_ker φ).1 x.1.property, (TwoSidedIdeal.mem_ker ψ).1 x.2.property]

@[simp] theorem fst_kerProd_apply (x : TwoSidedIdeal.ker φ × TwoSidedIdeal.ker ψ) :
    (kerProd φ ψ x).fst = x.1 := by simp [kerProd]

@[simp] theorem snd_kerProd_apply (x : TwoSidedIdeal.ker φ × TwoSidedIdeal.ker ψ) :
    (kerProd φ ψ x).snd = x.2 := by simp [kerProd]

@[simp] theorem fstHom_comp_kerProd :
    (fstHom φ ψ).comp (kerProd φ ψ) = (TwoSidedIdeal.ker φ).starAlgHom.comp (.fst ℂ _ _) :=
  fstHom_comp_lift _ _ _

@[simp] theorem sndHom_comp_kerProd :
    (sndHom φ ψ).comp (kerProd φ ψ) = (TwoSidedIdeal.ker ψ).starAlgHom.comp (.snd ℂ _ _) :=
  sndHom_comp_lift _ _ _

theorem kerProd_injective : Function.Injective (kerProd φ ψ) := fun x y h ↦
  Prod.ext (Subtype.ext (by simpa using congrArg fst h))
    (Subtype.ext (by simpa using congrArg snd h))

/-- The sequence `ker φ × ker ψ → A ×_C B → C` is exact. When `φ` and `ψ` are surjective, it is an
extension of `C`. -/
theorem exact_kerProd : Function.Exact (kerProd φ ψ) (φ.comp (fstHom φ ψ)) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx₁ : φ x.fst = 0 := by simpa using hx
    exact ⟨(⟨x.fst, (TwoSidedIdeal.mem_ker φ).2 hx₁⟩,
      ⟨x.snd, (TwoSidedIdeal.mem_ker ψ).2 (x.condition ▸ hx₁)⟩), ext (by simp) (by simp)⟩
  · rintro ⟨y, rfl⟩
    simpa using (TwoSidedIdeal.mem_ker φ).1 y.1.property

variable {ψ}

variable {φ} (ψ) in
/-- When `φ` is surjective, so is the second projection of the pullback. -/
theorem sndHom_surjective (hφ : Function.Surjective φ) : Function.Surjective (sndHom φ ψ) :=
  fun b => let ⟨a, ha⟩ := hφ (ψ b); ⟨mk φ ψ a b ha, rfl⟩

/-- When `ψ` is surjective, so is the first projection of the pullback. -/
theorem fstHom_surjective (hψ : Function.Surjective ψ) : Function.Surjective (fstHom φ ψ) :=
  fun a => let ⟨b, hb⟩ := hψ (φ a); ⟨mk φ ψ a b hb.symm, rfl⟩

/-- When `ψ` is surjective, the quotient of the pullback by the kernel of the first projection is
`⋆`-isomorphic to `A`. -/
def quotientKerFstHomEquiv (hψ : Function.Surjective ψ) :
    CStarPullback φ ψ ⧸ TwoSidedIdeal.ker (fstHom φ ψ) ≃⋆ₐ[ℂ] A :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective (fstHom_surjective φ hψ)

@[simp] theorem quotientKerFstHomEquiv_mk (hψ : Function.Surjective ψ) (x : CStarPullback φ ψ) :
    quotientKerFstHomEquiv φ hψ (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (fstHom φ ψ)) x) =
      x.fst :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk _ x

end Extension

end CStarPullback

end TauCeti

end
