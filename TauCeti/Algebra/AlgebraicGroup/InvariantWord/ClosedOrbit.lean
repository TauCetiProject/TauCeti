/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple.Semidirect
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Tuple
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
import TauCeti.AlgebraicGeometry.Quotient.Character
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation

/-!
# Invariants and crossed cocycles with closed gauge orbits

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, let a
group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism. A crossed cocycle `c` of `Γ` with
values in `G(k)` is the same as a lift `γ ↦ (c γ, q γ)` of `q` to `G(k) ⋊ Q`. This file shows how
the values of invariant functions control such a lift, if `G` is geometrically reductive.

First, two crossed cocycles with closed gauge orbits are gauge equivalent if all invariant
functions have the same values at both. The reason is that the points of the two crossed cocycles
have the same image in the affine quotient, and each fibre of the affine quotient by a geometrically
reductive group contains at most one closed orbit.

Next, let `δ` be a tuple of `n` elements of `Γ` such that the tuple `c ∘ δ` has a closed orbit, and
such that a gauge transformation that fixes the values of `c` at `δ` fixes `c`. Add an element
`σ : Γ` to this tuple, and compare the invariants of the `n + 1` elements `(δ, σ)` with those of
`(δ, 1)`. Suppose that they agree. The indicator functions of the components are invariant, so
`q σ = 1`. Both tuples have closed orbits, so a gauge transformation `g` moves one to the other. It
fixes the values at `δ`, so it fixes `c`, and `c σ = c 1 = 1`. So `σ` is in the kernel of the lift.
Finitely many invariants are sufficient, and they do not depend on `σ`.

A tuple with the condition on gauge transformations always exists, by
`TauCeti.crossedCocycleFunctor.exists_finset_determinesStabilizer` and
`TauCeti.crossedCocycleFunctor.DeterminesStabilizer.smul_eq`. The condition remains true if the
tuple becomes longer. So there is a tuple with both conditions if each tuple is a part of a tuple
with a closed orbit
(`TauCeti.crossedCocycleFunctor.exists_hasClosedGaugeOrbit_and_determinesStabilizer`).

## Main results

* `TauCeti.InvariantWordAlgebra.exists_smul_eq_of_forall_val_eq`: over an algebraically
  closed field, invariant functions separate closed gauge orbits for finite type groups under
  the stated surjectivity and reductivity assumptions.
* `TauCeti.InvariantWordAlgebra.exists_finset_forall_toSemidirectHom_eq_one`: finitely many
  invariants detect the kernel of the lift.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Section 4. The comparison of a tuple with
  its extension by one element is the argument of Proposition 4.7.
* J. Quast, *Deformations of G-valued pseudocharacters*, Section 3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry WithConv
open scoped CategoryTheory.Obj

universe u v w

namespace TauCeti.InvariantWordAlgebra

open ComoduleAlgebra crossedCocycleFunctor

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

attribute [local instance] specModObj

/-! ### Invariant functions separate closed orbits -/

section Separation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {N : CommAlgCat.{u} k ⥤ GrpCat.{u}} {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n)}
  {ν : 𝐏[k, H] ⟶ N}

/-- **Invariant functions separate closed gauge orbits.** Let `Spec H` be geometrically reductive
and of finite type over an algebraically closed field. Let each gauge transformation come from
a point of `Spec H`. If two crossed
cocycles have closed gauge orbits, and if each invariant function has the same value at both, then
they are gauge equivalent. -/
theorem exists_smul_eq_of_forall_val_eq (hH : Bialgebra.IsGeometricallyReductive k H)
    (hν : ∀ S, Function.Surjective (ν.app S).hom) {Δ : Type w} [Monoid Δ] {θ : Δ →* Q}
    {c c' : CrossedCocycle ((φ (.of k k)).comp θ)} (hc : HasClosedGaugeOrbit N φ hφ ν c)
    (hc' : HasClosedGaugeOrbit N φ hφ ν c')
    (h : ∀ F : cocycleInvariants N φ hφ θ, F.val (.of k k) c = F.val (.of k k) c') :
    ∃ n : N.obj (.of k k), n • c = c' := by
  obtain ⟨A, e, _⟩ := (hasClosedGaugeOrbit_def N φ hφ ν).1 hc
  let := (gaugeAction N φ hφ ν θ e).toComoduleAlgebra
  let p (d : CrossedCocycle ((φ (.of k k)).comp θ)) : A →ₐ[k] k :=
    ((e.homEquiv (Y := .of k k)).symm d).hom
  -- The section formula bundles `p d` again. By definition this recovers
  -- the morphism corresponding to `d` (`CommAlgCat.ofHom_hom`).
  have closed (d : CrossedCocycle ((φ (.of k k)).comp θ)) (hd : HasClosedGaugeOrbit N φ hφ ν d) :
      HasClosedOrbit H (p d) :=
    hasClosedOrbit_iff.2 ((hasClosedGaugeOrbit_iff N φ hφ ν e
      (x := (p d).toSection) (c := d) (p d).toUnit_comp_toSection).1 hd)
  have hp {a : A} (ha : a ∈ coinvariants k H A) : p c a = p c' a := by
    have := h ((cocycleInvariantsEquiv N φ hφ ν hν θ e).symm ⟨a, ha⟩)
    rwa [cocycleInvariantsEquiv_symm_apply, cocycleInvariantsEquiv_symm_apply] at this
  obtain ⟨g, hg⟩ := HasClosedOrbit.exists_pointAct_eq hH (closed c hc) (closed c' hc')
    (AlgHom.ext fun a ↦ hp a.property)
  refine ⟨((ν.app (.of k k)).hom g)⁻¹, (e.homEquiv (Y := .of k k)).symm.injective ?_⟩
  apply CommAlgCat.hom_ext
  exact (gaugeAction_act_homEquiv_symm N φ hφ ν θ e c g).symm.trans
    ((NaturalAction.pointAct_toComoduleAlgebra _ _ g).symm.trans hg)

end Separation

/-! ### Finitely many invariants detect the kernel -/

section Kernel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Group Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}
  {Γ : Type w} [Group Γ] {q : Γ →* Q} (c : CrossedCocycle ((φ (.of k k)).comp q))

variable {c} in
/-- The comparison of the tuples `(δ, σ)` and `(δ, 1)`, if both have the same image in `Q`. The
homomorphism `θ` has the values `q (δ i)` and `1`. -/
private theorem toSemidirectHom_eq_one_of_forall_val_eq
    (hH : Bialgebra.IsGeometricallyReductive k H) {n : ℕ} {δ : Fin n → Γ}
    (hδ : HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
      (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
    {σ : Γ} {θ : FreeGroup (Fin (n + 1)) →* Q}
    (hσ : q.comp (FreeGroup.lift (Fin.snoc δ σ : Fin (n + 1) → Γ)) = θ)
    (h₁ : q.comp (FreeGroup.lift (Fin.snoc δ 1 : Fin (n + 1) → Γ)) = θ)
    (h : ∀ F : cocycleInvariants 𝐏[k, H] φ hφ θ,
      F.val (.of k k) (c.comapOfEq (FreeGroup.lift (Fin.snoc δ σ : Fin (n + 1) → Γ))
        (by rw [MonoidHom.comp_assoc, hσ])) =
      F.val (.of k k) (c.comapOfEq (FreeGroup.lift (Fin.snoc δ 1 : Fin (n + 1) → Γ))
        (by rw [MonoidHom.comp_assoc, h₁]))) :
    c.toSemidirectHom σ = 1 := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_forall_val_eq hH
    (fun _ ↦ Function.surjective_id)
    (hδ.comapOfEq_lift hstab Fin.snoc_comp_castSucc hσ)
    (hδ.comapOfEq_lift hstab Fin.snoc_comp_castSucc h₁) h
  rw [← CrossedCocycle.comapOfEq_smul] at hg
  have hg' (i : Fin (n + 1)) : (g • c) ((Fin.snoc δ σ : Fin (n + 1) → Γ) i) =
      c ((Fin.snoc δ 1 : Fin (n + 1) → Γ) i) := by
    simpa only [CrossedCocycle.comapOfEq_apply, FreeGroup.lift_apply_of] using
      DFunLike.congr_fun hg (FreeGroup.of i)
  -- The gauge transformation `g` fixes `c ∘ δ`, so it fixes `c`.
  have hc : g • c = c := hstab g fun i ↦ by simpa using hg' i.castSucc
  have hl : c σ = 1 := by simpa [hc] using hg' (Fin.last n)
  have hr : q σ = 1 := by
    simpa using DFunLike.congr_fun (hσ.trans h₁.symm) (FreeGroup.of (Fin.last n))
  exact SemidirectProduct.ext (by simpa using hl) (by simpa using hr)

/-- **Finitely many invariants detect the kernel.** Let `Spec H` be geometrically reductive
and of finite type. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and
such that each gauge transformation that fixes the values of `c` at `δ` fixes `c`. There is a finite
set `s` of invariant functions on `n + 1` elements with this property: if each function of `s` has
the same value at the tuples `(δ, σ)` and `(δ, 1)`, then `σ` is in the kernel of the lift
`γ ↦ (c γ, q γ)`. -/
theorem exists_finset_forall_toSemidirectHom_eq_one
    (hH : Bialgebra.IsGeometricallyReductive k H) {n : ℕ} {δ : Fin n → Γ}
    (hδ : HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
      (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c) :
    ∃ s : Finset (invariants _ φ hφ (n + 1)), ∀ σ : Γ,
      (∀ f ∈ s, evalCocycle c (ι _ φ hφ q (Fin.snoc δ σ) f) =
        evalCocycle c (ι _ φ hφ q (Fin.snoc δ 1) f)) → c.toSemidirectHom σ = 1 := by
  classical
  let t (τ : Γ) : Fin (n + 1) → Γ := Fin.snoc δ τ
  let θ : FreeGroup (Fin (n + 1)) →* Q := q.comp (FreeGroup.lift (t 1))
  obtain ⟨A, hA, ⟨e⟩⟩ := exists_finiteType_corepresentableBy
    (fun R ↦ (φ R).comp θ) (fun _ _ f δ n ↦ hφ f _ n) (HopfAlgebra.pointsCorepresentableBy H)
  obtain ⟨f₀, hf₀⟩ := exists_val_eq_ite_right_eq 𝐏[k, H] φ hφ (q ∘ t 1)
  obtain ⟨s, hs⟩ := e.exists_finset_forall_val_eq
  choose E hE using toCocycleInvariants_surjective 𝐏[k, H] φ hφ θ
  refine ⟨insert f₀ (s.image E), fun σ hσ ↦ ?_⟩
  have hf₀' (τ : Γ) : evalCocycle c (ι _ φ hφ q (t τ) f₀) = if q ∘ t τ = q ∘ t 1 then 1 else 0 :=
    (evalCocycle_ι c _ f₀).trans <| (hf₀ _ _).trans <|
      congrArg (fun r : Fin (n + 1) → Q ↦ if r = q ∘ t 1 then (1 : k) else 0) <|
        funext fun i ↦ c.right_toSemidirectHom (t τ i)
  -- The indicator function of the component of `(δ, 1)` shows that `σ` acts trivially.
  have hr : q ∘ t σ = q ∘ t 1 := by
    by_contra h
    have h₀ := hσ f₀ (Finset.mem_insert_self _ _)
    rw [hf₀', hf₀', ite_eq_right h, ite_eq_left rfl] at h₀
    exact zero_ne_one h₀
  have hθ : q.comp (FreeGroup.lift (t σ)) = θ := by
    rw [FreeGroup.comp_lift, hr, ← FreeGroup.comp_lift]
  refine toSemidirectHom_eq_one_of_forall_val_eq hH hδ hstab hθ rfl <| hs _ _ _ fun F hF ↦ ?_
  rw [← hE F, toCocycleInvariants_val_comapOfEq_lift c hθ,
    toCocycleInvariants_val_comapOfEq_lift c (γ := t 1) rfl]
  exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem E hF))

end Kernel

end TauCeti.InvariantWordAlgebra

namespace TauCeti.InvariantWordAlgebra

local notation "𝐏[" K ", " C "]" => HopfAlgebra.pointsFunctor (R := K) (H := C)

section Gauge

open TauCeti.HopfAlgebra TauCeti.ComoduleAlgebra

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
variable {Q : Type v} [Monoid Q] (φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x))

/-- The orbit of a tuple is closed precisely when its free cocycle has closed gauge orbit. -/
theorem hasClosedOrbit_tupleEval_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : FreeGroup ι →* Q) (x : ι → 𝐏[k, H].obj (.of k k)) :
    letI := (tupleAction φ hφ θ).toComoduleAlgebra
    HasClosedOrbit H (tupleEval x) ↔
      crossedCocycleFunctor.HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _)
        (CrossedCocycle.ofFreeGroup (α := (φ (.of k k)).comp θ) x) := by
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  rw [hasClosedOrbit_iff]
  symm
  apply crossedCocycleFunctor.hasClosedGaugeOrbit_iff 𝐏[k, H] φ hφ (𝟙 _)
    (cocycleCorepresentableBy φ hφ θ)
  rw [cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup]
  exact (tupleEval x).toUnit_comp_toSection

end Gauge

end TauCeti.InvariantWordAlgebra
