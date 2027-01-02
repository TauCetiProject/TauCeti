/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Algebra.Group.End

/-!
# Condensed families of points of an affine group

Let `R` be a topological ring, for instance `ℤ_ℓ`, let `H` be a commutative Hopf algebra over `R`,
the coordinate ring of an affine group `G`, and let `A` be an `R`-algebra without a topology. A
family `x : X → G(A)` of points, indexed by a topological space `X`, is *condensed* if, for each
function `h` in `H`, the function `t ↦ h (x t)` from `X` to `A` is FG-continuous on the compact
subsets of `X` (`TauCeti.FGContinuousOnCompacts`): on a compact subset it takes values in a finitely
generated `R`-submodule of `A` and is continuous for the module topology of this submodule. For an
`ℓ`-adic group this is the continuity condition of Fargues and Scholze.

For a compact space `X`, the condensed families are the points of `G` in the algebra of
FG-continuous functions `X → A`. So, for compact Hausdorff `X`, they are the sections over `X` of
the condensed group of points of `G` in the relatively discrete condensed algebra of `A`.

## Main definitions

* `TauCeti.IsCondensedFamily x`: the family `x` of points of an affine group is condensed.
* `TauCeti.condensedFamilies`: the group of condensed families.
* `TauCeti.fgContinuousPointsMulEquiv`: for a compact space `S`, the points with values in the
  FG-continuous functions on `S` are the condensed families on `S`.
* `TauCeti.condensedFamiliesAction`: the action of the continuous functions to a discrete group on
  the condensed families.

## Main results

* `TauCeti.isCondensedFamily_iff_of_adjoin_eq_top`: it suffices to test the functions of a set that
  generates the coordinate ring.
* `IsOpenQuotientMap.isCondensedFamily_iff`: for an open quotient map from a weakly locally compact
  space, a family on the quotient is condensed exactly when its pullback is.
* `IsLocallyConstant.isCondensedFamily_apply`: a locally constant choice among condensed families is
  condensed.
* `TauCeti.fgContinuousOnCompacts_const_mul_mul_const_apply`: multiplying a family on both sides by
  fixed points preserves continuity with finite coefficient models on compact subsets.
* `TauCeti.isCondensedFamily_iff_isLocallyConstant_of_isOpen_torsionOf`: if the coordinate ring is
  of finite type and each element of `A` has an open annihilator in `R`, the condensed families on a
  weakly locally compact space are the locally constant ones.
* `TauCeti.IsCondensedFamily.isClosed_eq`: over a noetherian compact Hausdorff ring, two
  condensed families on a weakly locally compact space agree on a closed set.
  `TauCeti.isClosed_setOf_eq_of_fgContinuousOnCompacts_apply` is the same for an affine scheme over
  another ring than the continuity.
* `TauCeti.fgContinuousOnCompacts_mul_apply`: the pointwise product of two families of points whose
  coordinates are FG-continuous on compact subsets has this property too. Here the affine group can
  be defined over another ring than the continuity. `TauCeti.fgContinuous_mul_apply` is the same for
  FG-continuous coordinates.
* `TauCeti.IsCondensedFamily.exists_monoidHom_mapDomain_eq`: a condensed homomorphism that lands in
  a closed subgroup on a dense subset does so everywhere.
* `TauCeti.IsCondensedFamily.pointsAction`: condensed families are stable under a locally constant
  family of automorphisms of the group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat (pointsAction)
open scoped Coalgebra

namespace TauCeti

variable {R H A B X Y : Type*} [CommRing R] [TopologicalSpace R] [CommRing H] [CommRing A]
  [Algebra R A] [CommRing B] [Algebra R B] [TopologicalSpace X] [TopologicalSpace Y]

section Algebra

variable [Algebra R H]

/-- A family `x` of `A`-valued points of the affine scheme of `H`, for instance of an affine group,
indexed by a topological space, is *condensed* if, for each `h` in `H`, the function `t ↦ h (x t)`
is FG-continuous on compact subsets. -/
def IsCondensedFamily (x : X → WithConv (H →ₐ[R] A)) : Prop :=
  ∀ h : H, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h

/-- A family of points is condensed exactly when all its coordinates are FG-continuous on compact
subsets. -/
theorem isCondensedFamily_iff {x : X → WithConv (H →ₐ[R] A)} :
    IsCondensedFamily x ↔ ∀ h : H, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h := .rfl

namespace IsCondensedFamily

variable {x y : X → WithConv (H →ₐ[R] A)}

/-- A condensed family stays condensed after a continuous change of the index. -/
theorem comp (hx : IsCondensedFamily x) {g : Y → X} (hg : Continuous g) :
    IsCondensedFamily fun t ↦ x (g t) :=
  fun h ↦ (hx h).comp hg

/-- A constant family is condensed. -/
theorem const (a : WithConv (H →ₐ[R] A)) : IsCondensedFamily fun _ : X ↦ a :=
  fun h ↦ .const (a.ofConv h)

end IsCondensedFamily

/-- A family of points on a quotient of a weakly locally compact space by an open quotient map is
condensed exactly when its pullback is. -/
theorem _root_.IsOpenQuotientMap.isCondensedFamily_iff [WeaklyLocallyCompactSpace Y] {π : Y → X}
    (hπ : IsOpenQuotientMap π) {x : X → WithConv (H →ₐ[R] A)} :
    IsCondensedFamily x ↔ IsCondensedFamily fun t ↦ x (π t) :=
  forall_congr' fun _ ↦ hπ.fgContinuousOnCompacts_iff

/-- A family that is chosen by a locally constant index among condensed families is condensed. -/
theorem _root_.IsLocallyConstant.isCondensedFamily_apply {ι : Type*} {q : X → ι}
    (hq : IsLocallyConstant q) {x : ι → X → WithConv (H →ₐ[R] A)}
    (hx : ∀ i, IsCondensedFamily (x i)) : IsCondensedFamily fun t ↦ x (q t) t :=
  fun h ↦ hq.fgContinuousOnCompacts_apply (F := fun i t ↦ (x i t).ofConv h) fun i ↦ hx i h

/-- A locally constant family is condensed. -/
theorem IsCondensedFamily.of_isLocallyConstant {x : X → WithConv (H →ₐ[R] A)}
    (hx : IsLocallyConstant x) : IsCondensedFamily x :=
  hx.isCondensedFamily_apply (x := fun a _ ↦ a) .const

/-- **A family of points is condensed if the coordinates in a generating set of the coordinate ring
are FG-continuous on compact subsets.** -/
theorem isCondensedFamily_iff_of_adjoin_eq_top [IsTopologicalRing R] {s : Set H}
    (hs : Algebra.adjoin R s = ⊤) {x : X → WithConv (H →ₐ[R] A)} :
    IsCondensedFamily x ↔ ∀ h ∈ s, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h := by
  refine ⟨fun hx h _ ↦ hx h, fun hx h ↦ ?_⟩
  have hh : h ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hh using Algebra.adjoin_induction with
  | mem h hh => exact hx h hh
  | algebraMap r => simpa using .const (algebraMap R A r)
  | add h h' _ _ ih ih' => simpa using ih.add ih'
  | mul h h' _ _ ih ih' => simpa using ih.mul ih'

/-- **Condensed families for discrete coefficients.** Let the coordinate ring be of finite type, and
let each element of `A` have an open annihilator in `R`; for `R = ℤ_ℓ` this holds if `A` is an
`𝔽_ℓ`-algebra. On a weakly locally compact space, the condensed families of `A`-valued points are
the locally constant ones. -/
theorem isCondensedFamily_iff_isLocallyConstant_of_isOpen_torsionOf [ContinuousAdd R]
    [Algebra.FiniteType R H] [WeaklyLocallyCompactSpace X]
    (hA : ∀ a : A, IsOpen (Ideal.torsionOf R A a : Set R)) {x : X → WithConv (H →ₐ[R] A)} :
    IsCondensedFamily x ↔ IsLocallyConstant x := by
  refine ⟨fun hx ↦ (IsLocallyConstant.iff_eventually_eq x).2 fun t ↦ ?_, .of_isLocallyConstant⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  have h (h : H) := (IsLocallyConstant.iff_eventually_eq _).1
    ((fgContinuousOnCompacts_iff_isLocallyConstant_of_isOpen_torsionOf hA).1 (hx h)) t
  filter_upwards [(Filter.eventually_all_finset s).2 fun a _ ↦ h a] with t' ht'
  exact ofConv_injective (AlgHom.ext_of_adjoin_eq_top hs ht')

omit [Algebra R H] in
/-- Let `R` be a noetherian compact Hausdorff ring. Two families of points on a weakly locally
compact space whose coordinates are FG-continuous over `R` on compact subsets agree on a closed set.
The points are those of an affine scheme over a commutative ring `k`, with values in a commutative
algebra `A` over `k` and over `R`. -/
theorem isClosed_setOf_eq_of_fgContinuousOnCompacts_apply [IsTopologicalRing R] [CompactSpace R]
    [T2Space R] [IsNoetherianRing R] [WeaklyLocallyCompactSpace X] {k : Type*} [CommRing k]
    [Algebra k H] [Algebra k A] {x y : X → WithConv (H →ₐ[k] A)}
    (hx : ∀ h, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h)
    (hy : ∀ h, FGContinuousOnCompacts R fun t ↦ (y t).ofConv h) : IsClosed {t | x t = y t} := by
  have h : {t | x t = y t} = ⋂ h, {t | (x t).ofConv h = (y t).ofConv h} := by
    ext t
    simp [WithConv.ext_iff, AlgHom.ext_iff]
  exact h ▸ isClosed_iInter fun h ↦ (hx h).isClosed_eq (hy h)

/-- Over a noetherian compact Hausdorff ring, two condensed families on a weakly locally compact
space agree on a closed set. -/
protected theorem IsCondensedFamily.isClosed_eq [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsNoetherianRing R] [WeaklyLocallyCompactSpace X] {x y : X → WithConv (H →ₐ[R] A)}
    (hx : IsCondensedFamily x) (hy : IsCondensedFamily y) : IsClosed {t | x t = y t} :=
  isClosed_setOf_eq_of_fgContinuousOnCompacts_apply (isCondensedFamily_iff.1 hx)
    (isCondensedFamily_iff.1 hy)

variable (R H A) in
/-- **Condensed families on a compact space.** For a compact space `S`, a point of an affine scheme
with values in the FG-continuous functions `S → A` is a condensed family of points with values in
`A`, by evaluation at the elements of `S`. For an affine group, this is an isomorphism of groups
(`TauCeti.fgContinuousPointsMulEquiv`). -/
def fgContinuousPointsEquiv [IsTopologicalRing R] (S : Type*) [TopologicalSpace S]
    [CompactSpace S] : WithConv (H →ₐ[R] fgContinuousSubalgebra R S A) ≃
      {x : S → WithConv (H →ₐ[R] A) // IsCondensedFamily x} where
  toFun x := ⟨fun s ↦ toConv
      ((Pi.evalAlgHom R _ s).comp ((fgContinuousSubalgebra R S A).val.comp x.ofConv)), fun h ↦ by
    simpa using mem_fgContinuousSubalgebra.1 (x.ofConv h).property⟩
  invFun x := toConv ((AlgHom.pi fun s ↦ (x.val s).ofConv).codRestrict _ fun h ↦
    mem_fgContinuousSubalgebra.2 (fgContinuousOnCompacts_iff_fgContinuous.1 (x.property h)))
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- The member at `s` of the condensed family of a point `x` sends `h` to the value at `s` of the
FG-continuous function `x h`. -/
@[simp]
theorem ofConv_fgContinuousPointsEquiv_apply [IsTopologicalRing R] (S : Type*) [TopologicalSpace S]
    [CompactSpace S] (x : WithConv (H →ₐ[R] fgContinuousSubalgebra R S A)) (s : S) (h : H) :
    ((fgContinuousPointsEquiv R H A S x).val s).ofConv h = (x.ofConv h : S → A) s := (rfl)

/-- The point of a condensed family `x` sends `h` to the FG-continuous function `s ↦ h (x s)`. -/
@[simp]
theorem coe_fgContinuousPointsEquiv_symm_apply [IsTopologicalRing R] (S : Type*)
    [TopologicalSpace S] [CompactSpace S]
    (x : {x : S → WithConv (H →ₐ[R] A) // IsCondensedFamily x}) (h : H) (s : S) :
    (((fgContinuousPointsEquiv R H A S).symm x).ofConv h : S → A) s = (x.val s).ofConv h := (rfl)

end Algebra

/-- The pointwise product of two families of points whose coordinates are FG-continuous over `R` has
FG-continuous coordinates. The points are those of an affine monoid over a commutative ring `k` with
values in a commutative algebra `A` over `k` and over `R`. -/
theorem fgContinuous_mul_apply [IsTopologicalRing R] {k : Type*} [CommRing k]
    [Bialgebra k H] [Algebra k A] {x y : X → WithConv (H →ₐ[k] A)}
    (hx : ∀ h, FGContinuous R fun t ↦ (x t).ofConv h)
    (hy : ∀ h, FGContinuous R fun t ↦ (y t).ofConv h) (h : H) :
    FGContinuous R fun t ↦ (x t * y t).ofConv h := by
  simpa only [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)] using .sum fun i _ ↦ (hx _).mul (hy _)

/-- **The pointwise product of two families of points whose coordinates are FG-continuous on compact
subsets has this property too.** The points are those of an affine monoid over a commutative ring
`k` with values in a commutative algebra `A` over `k` and over `R`, and the continuity is over
`R`. -/
theorem fgContinuousOnCompacts_mul_apply [IsTopologicalRing R] {k : Type*} [CommRing k]
    [Bialgebra k H] [Algebra k A] {x y : X → WithConv (H →ₐ[k] A)}
    (hx : ∀ h, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h)
    (hy : ∀ h, FGContinuousOnCompacts R fun t ↦ (y t).ofConv h) (h : H) :
    FGContinuousOnCompacts R fun t ↦ (x t * y t).ofConv h :=
  fgContinuousOnCompacts_iff.2 fun K hK ↦
    fgContinuous_mul_apply (x := fun t : K ↦ x t) (y := fun t : K ↦ y t)
      (fun h ↦ fgContinuousOnCompacts_iff.1 (hx h) K hK)
      (fun h ↦ fgContinuousOnCompacts_iff.1 (hy h) K hK) h

/-- **The translates on both sides of a family of points whose coordinates are FG-continuous on
compact subsets have this property too.** Unlike for the product of two varying families, the
operations of `R` need not be continuous. -/
theorem fgContinuousOnCompacts_const_mul_mul_const_apply {R k H A : Type*} [CommSemiring R]
    [TopologicalSpace R] [CommSemiring k] [Semiring H] [Bialgebra k H] [CommSemiring A]
    [Algebra R A] [Algebra k A] {x : X → WithConv (H →ₐ[k] A)}
    (hx : ∀ h, FGContinuousOnCompacts R fun t ↦ (x t).ofConv h)
    (a b : WithConv (H →ₐ[k] A)) (h : H) :
    FGContinuousOnCompacts R fun t ↦ (a * x t * b).ofConv h := by
  simp only [AlgHom.convMul_apply_eq_sum _ _ (ℛ k _), Finset.sum_mul]
  exact .sum fun i _ ↦ .sum fun j _ ↦
    ((hx _).map (LinearMap.mulLeft R _)).map (LinearMap.mulRight R _)

namespace IsCondensedFamily

section Bialgebra

variable [Bialgebra R H] {x y : X → WithConv (H →ₐ[R] A)}

/-- A homomorphism of the algebras of values preserves condensed families. -/
theorem mapValue (hx : IsCondensedFamily x) (φ : A →ₐ[R] B) :
    IsCondensedFamily fun t ↦ AlgHom.mapValue φ (x t) :=
  fun h ↦ by simpa using (hx h).map φ.toLinearMap

/-- A homomorphism of affine monoids, for instance of affine groups, preserves condensed
families. -/
theorem mapDomain {K : Type*} [CommRing K] [Bialgebra R K] (hx : IsCondensedFamily x)
    (φ : K →ₐc[R] H) : IsCondensedFamily fun t ↦ BialgHom.mapDomain φ (x t) :=
  fun k ↦ by simpa using hx (φ k)

/-- The pointwise product of two condensed families is condensed. -/
theorem mul [IsTopologicalRing R] (hx : IsCondensedFamily x) (hy : IsCondensedFamily y) :
    IsCondensedFamily fun t ↦ x t * y t :=
  isCondensedFamily_iff.2 <|
    fgContinuousOnCompacts_mul_apply (isCondensedFamily_iff.1 hx) (isCondensedFamily_iff.1 hy)

/-- **Condensed homomorphisms that land in a closed subgroup on a dense subset.** Let `f` be a
surjective homomorphism of coordinate rings, that is, a closed embedding `G → G'` of affine monoids,
over a noetherian compact Hausdorff ring. Let `x : Γ →* G'(A)` be a condensed homomorphism on a
weakly locally compact monoid whose restriction along a map `ι : D → Γ` with dense image has values
in `G(A)`. Then `x` has values in `G(A)`, and it is condensed as a homomorphism to `G(A)`. -/
theorem exists_monoidHom_mapDomain_eq [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsNoetherianRing R] {K D Γ : Type*} [CommRing K] [Bialgebra R K] [Monoid Γ]
    [TopologicalSpace Γ] [WeaklyLocallyCompactSpace Γ] {f : K →ₐc[R] H}
    (hf : Function.Surjective f) {ι : D → Γ} (hι : DenseRange ι)
    {x : Γ →* WithConv (K →ₐ[R] A)} (hx : IsCondensedFamily x) {g : D → WithConv (H →ₐ[R] A)}
    (hg : ∀ d, BialgHom.mapDomain f (g d) = x (ι d)) :
    ∃ Φ : Γ →* WithConv (H →ₐ[R] A), IsCondensedFamily Φ ∧ (∀ d, Φ (ι d) = g d) ∧
      ∀ γ, BialgHom.mapDomain f (Φ γ) = x γ := by
  have hker (γ : Γ) (a : K) (ha : f a = 0) : (x γ).ofConv a = 0 := by
    refine hι.induction_on (p := fun γ ↦ (x γ).ofConv a = 0) γ
      ((isCondensedFamily_iff.1 hx a).isClosed_eq (.const 0)) fun d ↦ ?_
    simp [← hg, ha]
  have hlift (γ : Γ) : ∃ y, BialgHom.mapDomain f y = x γ := by
    refine ⟨toConv (AlgHom.liftOfSurjective (f : K →ₐ[R] H) hf (x γ).ofConv fun a ha ↦
      hker γ a ha), ?_⟩
    ext a
    exact Eq.trans (by simp) (AlgHom.liftOfSurjective_apply (f : K →ₐ[R] H) hf (x γ).ofConv
      (fun a ha ↦ hker γ a ha) a)
  have hinj := BialgHom.mapDomain_injective_of_surjective (A := A) f hf
  choose Φ hΦ using hlift
  refine ⟨⟨⟨Φ, hinj (by rw [hΦ, map_one, map_one])⟩,
    fun a b ↦ hinj (by simp only [map_mul, hΦ])⟩, ?_,
    fun d ↦ hinj ((hΦ _).trans (hg d).symm), hΦ⟩
  refine isCondensedFamily_iff.2 (hf.forall.2 fun b ↦ ?_)
  simpa [← hΦ] using isCondensedFamily_iff.1 hx b

end Bialgebra

/-- The pointwise inverse of a condensed family is condensed. -/
theorem inv [HopfAlgebra R H] {x : X → WithConv (H →ₐ[R] A)} (hx : IsCondensedFamily x) :
    IsCondensedFamily fun t ↦ (x t)⁻¹ :=
  fun h ↦ by simpa using hx (HopfAlgebra.antipode R h)

end IsCondensedFamily

section Group

variable [HopfAlgebra R H] [IsTopologicalRing R]

variable (R H A X) in
/-- The group of condensed families of points of an affine group. -/
def condensedFamilies : Subgroup (X → WithConv (H →ₐ[R] A)) where
  carrier := {x | IsCondensedFamily x}
  one_mem' := .const 1
  mul_mem' := .mul
  inv_mem' := .inv

@[simp]
theorem mem_condensedFamilies {x : X → WithConv (H →ₐ[R] A)} :
    x ∈ condensedFamilies R H A X ↔ IsCondensedFamily x := .rfl

variable (R H A) in
/-- For a compact space `S`, the group of points of an affine group with values in the
FG-continuous functions `S → A` is the group of condensed families on `S`. It is the restriction of
the isomorphism `AlgHom.piValueMulEquiv` for the points with values in all functions `S → A`. -/
noncomputable def fgContinuousPointsMulEquiv (S : Type*) [TopologicalSpace S] [CompactSpace S] :
    WithConv (H →ₐ[R] fgContinuousSubalgebra R S A) ≃* condensedFamilies R H A S where
  __ := (AlgHom.piValueMulEquiv.toMonoidHom.comp
    (AlgHom.mapValue (fgContinuousSubalgebra R S A).val)).codRestrict (condensedFamilies R H A S)
      fun x ↦ isCondensedFamily_iff.2 fun h ↦ by
        simpa using mem_fgContinuousSubalgebra.1 (x.ofConv h).property
  invFun x := (fgContinuousPointsEquiv R H A S).symm ⟨x.val, x.property⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- The member at `s` of the condensed family of a point `x` sends `h` to the value at `s` of the
FG-continuous function `x h`. -/
@[simp]
theorem ofConv_fgContinuousPointsMulEquiv_apply (S : Type*) [TopologicalSpace S] [CompactSpace S]
    (x : WithConv (H →ₐ[R] fgContinuousSubalgebra R S A)) (s : S) (h : H) :
    ((fgContinuousPointsMulEquiv R H A S x).val s).ofConv h = (x.ofConv h : S → A) s := by
  simp [fgContinuousPointsMulEquiv]

/-- The point of a condensed family `x` sends `h` to the FG-continuous function `s ↦ h (x s)`. -/
@[simp]
theorem coe_fgContinuousPointsMulEquiv_symm_apply (S : Type*) [TopologicalSpace S] [CompactSpace S]
    (x : condensedFamilies R H A S) (h : H) (s : S) :
    (((fgContinuousPointsMulEquiv R H A S).symm x).ofConv h : S → A) s = (x.val s).ofConv h := by
  simp [fgContinuousPointsMulEquiv]

end Group

section Action

variable {H : _root_.CommHopfAlgCat R} {Q : Type*}

/-- A locally constant family of automorphisms of the group, given by an action of a monoid `Q` on
its coordinate ring, preserves condensed families. -/
theorem IsCondensedFamily.pointsAction [Monoid Q] (ρ : Q →* Aut H) {x : X → WithConv (H →ₐ[R] A)}
    (hx : IsCondensedFamily x) {q : X → Q} (hq : IsLocallyConstant q) :
    IsCondensedFamily fun t ↦ CommHopfAlgCat.pointsAction ρ A (q t) (x t) :=
  hq.isCondensedFamily_apply (x := fun q t ↦ CommHopfAlgCat.pointsAction ρ A q (x t)) fun q h ↦ by
    simpa using hx (((ρ q)⁻¹).asIso.hom.hom h)

variable [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [IsTopologicalRing R]

variable (A X) in
/-- The continuous functions from `X` to a discrete group `Q` that acts on an affine group act on
the group of condensed families, pointwise. For compact Hausdorff `X`, this is the action of the
sections over `X` of the condensed group `Q` on those of the condensed group of points. -/
noncomputable def condensedFamiliesAction (ρ : Q →* Aut H) :
    C(X, Q) →* MulAut (condensedFamilies R H A X) :=
  MonoidHom.restrictMulAut
    (MonoidHom.piMulAut fun t ↦ (pointsAction ρ A).comp (FunLike.evalMonoidHom C(X, Q) t))
    (condensedFamilies R H A X) fun q _ hx ↦
      mem_condensedFamilies.2 <| isCondensedFamily_iff.2 fun h ↦ by
        simpa using isCondensedFamily_iff.1
          (hx.pointsAction ρ ((IsLocallyConstant.iff_continuous _).2 q.continuous)) h

@[simp]
theorem coe_condensedFamiliesAction_apply (ρ : Q →* Aut H) (q : C(X, Q))
    (x : condensedFamilies R H A X) (t : X) :
    (condensedFamiliesAction A X ρ q x : X → WithConv (H →ₐ[R] A)) t =
      pointsAction ρ A (q t) ((x : X → WithConv (H →ₐ[R] A)) t) := by
  simp [condensedFamiliesAction]

end Action

end TauCeti
