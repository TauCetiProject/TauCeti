/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change of the centralizer of a set of endomorphisms

Let `V` be a module over a commutative ring `F`, let `S` be a set of endomorphisms of `V`, and let
`Z` be the centralizer of `S` in `Module.End F V`. Let `R` be a commutative `F`-algebra that is free
as an `F`-module, and let `Z_R` be the centralizer in `Module.End R (R ⊗[F] V)` of the base changes
of the elements of `S`. This file proves that `r ⊗ f ↦ r • (1 ⊗ f)` is an isomorphism
`R ⊗[F] Z ≃ₐ[R] Z_R` if `V` is finitely generated over `S`: there is a finite subset of `V` that
lies in no proper `S`-stable submodule. The module `V` need not be finite over `F`. For example, `V`
can be a finite-dimensional vector space over an infinite field extension of `F`, if `S` contains
the scalars of this extension.

## Main results

* `Subalgebra.centralizerBaseChange`: the algebra homomorphism `R ⊗[F] Z →ₐ[R] Z_R`.
* `Subalgebra.centralizerBaseChange_injective`: it is injective if `R` is free over `F`.
* `Subalgebra.centralizerBaseChangeEquiv`: it is an isomorphism if also `V` is finitely generated
  over `S`.
-/

public section

open TensorProduct

namespace Subalgebra

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] (R : Type*) [CommRing R]
  [Algebra F R] (S : Set (Module.End F V))

/-- The homomorphism `r ⊗ f ↦ r • (1 ⊗ f)` on the base change of the centralizer of `S`, with values
in all endomorphisms. -/
private noncomputable def centralizerBaseChangeAux :
    R ⊗[F] centralizer F S →ₐ[R] Module.End R (R ⊗[F] V) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _)
    ((Module.End.baseChangeHom F R V).comp (centralizer F S).val) fun r _ ↦ Algebra.commutes r _

private theorem centralizerBaseChangeAux_tmul (r : R) (f : centralizer F S) :
    centralizerBaseChangeAux R S (r ⊗ₜ f) = r • (f : Module.End F V).baseChange R :=
  (Algebra.TensorProduct.lift_tmul ..).trans (Algebra.smul_def r _).symm

private theorem centralizerBaseChangeAux_mem (t : R ⊗[F] centralizer F S) :
    centralizerBaseChangeAux R S t ∈ centralizer R (LinearMap.baseChange R '' S) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨a, ha, rfl⟩
  induction t with
  | tmul r f =>
    have h := (mem_centralizer_iff F).1 f.property a ha
    rw [centralizerBaseChangeAux_tmul, mul_smul_comm, smul_mul_assoc, ← LinearMap.baseChange_mul,
      ← LinearMap.baseChange_mul, h]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

/-- The homomorphism `r ⊗ f ↦ r • (1 ⊗ f)` from the base change of the centralizer of `S` to the
centralizer of the base change of `S`. -/
noncomputable def centralizerBaseChange :
    R ⊗[F] centralizer F S →ₐ[R] centralizer R (LinearMap.baseChange R '' S) :=
  (centralizerBaseChangeAux R S).codRestrict _ (centralizerBaseChangeAux_mem R S)

variable {R S}

@[simp]
theorem coe_centralizerBaseChange_tmul (r : R) (f : centralizer F S) :
    (centralizerBaseChange R S (r ⊗ₜ f) : Module.End R (R ⊗[F] V)) =
      r • (f : Module.End F V).baseChange R :=
  centralizerBaseChangeAux_tmul R S r f

section Basis

variable {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F R)

/-- In a basis of `R`, the image of `t` acts on `1 ⊗ v` by the coordinates of `t`. -/
private theorem equivFinsupp_centralizerBaseChange (t : R ⊗[F] centralizer F S) (v : V) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b
        ((centralizerBaseChange R S t : Module.End R (R ⊗[F] V)) (1 ⊗ₜ v)) i =
      (TensorProduct.equivFinsuppOfBasisLeft b t i : Module.End F V) v := by
  induction t with
  | tmul r f => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- The coordinates in a basis of `R` commute with the base change of an endomorphism of `V`. -/
private theorem equivFinsupp_baseChange (f : Module.End F V) (x : R ⊗[F] V) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (f.baseChange R x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | tmul r v => simp
  | add x y hx hy => simp [hx, hy]

end Basis

variable [Module.Free F R]

/-- Base change of the centralizer is injective along a free algebra. -/
theorem centralizerBaseChange_injective : Function.Injective (centralizerBaseChange R S) := by
  classical
  let b := Module.Free.chooseBasis F R
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  refine (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i ↦ ?_)
  refine Subtype.ext (LinearMap.ext fun v ↦ ?_)
  simpa [ht] using (equivFinsupp_centralizerBaseChange b t v i).symm

/-- Base change of the centralizer of `S` is surjective along a free algebra if a finite subset `s`
of `V` lies in no proper `S`-stable submodule. -/
theorem centralizerBaseChange_surjective {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤) :
    Function.Surjective (centralizerBaseChange R S) := by
  classical
  intro g
  let ι := Module.Free.ChooseBasisIndex F R
  let b : Module.Basis ι F R := Module.Free.chooseBasis F R
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  -- the coordinates `g i` of `v ↦ g (1 ⊗ v)` commute with `S`
  let c (i) : V →ₗ[F] V :=
    FunLike.evalLinearMap F (ι →₀ V) i ∘ₗ e.toLinearMap ∘ₗ (g.val.restrictScalars F) ∘ₗ
      TensorProduct.mk F R V 1
  have hc (i v) : c i v = e (g.val (1 ⊗ₜ v)) i := rfl
  have hcS (i) (a) (ha : a ∈ S) (v) : a (c i v) = c i (a v) := by
    have hg := LinearMap.congr_fun ((mem_centralizer_iff R).1 g.property _ ⟨a, ha, rfl⟩) (1 ⊗ₜ v)
    rw [hc, hc, ← equivFinsupp_baseChange]
    exact congr(e $hg i)
  -- almost all of them vanish on the finite set `s`, and so on `V`
  let J : Finset _ := hs.toFinset.biUnion fun v ↦ (e (g.val (1 ⊗ₜ v))).support
  have hJ (i) (hi : i ∉ J) : c i = 0 := by
    refine LinearMap.ker_eq_top.1 (h _ (fun v hv ↦ ?_) fun a ha x hx ↦ ?_)
    · by_contra hne
      exact hi (Finset.mem_biUnion.2 ⟨v, hs.mem_toFinset.2 hv, Finsupp.mem_support_iff.2 hne⟩)
    · rw [LinearMap.mem_ker, ← hcS i a ha, LinearMap.mem_ker.1 hx, map_zero]
  let z (i) : centralizer F S :=
    ⟨c i, (mem_centralizer_iff F).2 fun a ha ↦ LinearMap.ext fun v ↦ hcS i a ha v⟩
  let t := (TensorProduct.equivFinsuppOfBasisLeft b).symm
    (Finsupp.onFinset J z fun i hi ↦ by_contra fun hiJ ↦ hi (Subtype.ext (hJ i hiJ)))
  refine ⟨t, Subtype.ext (TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun v ↦ e.injective (Finsupp.ext fun i ↦ ?_))))⟩
  have ht : TensorProduct.equivFinsuppOfBasisLeft b t = Finsupp.onFinset J z _ :=
    LinearEquiv.apply_symm_apply _ _
  exact (equivFinsupp_centralizerBaseChange b t v i).trans <|
    (congrArg (fun q ↦ ((q i : centralizer F S) : Module.End F V) v) ht).trans (hc i v)

/-- **The centralizer commutes with base change.** Let `R` be free over `F`, and let a finite subset
`s` of `V` lie in no proper `S`-stable submodule. Then `r ⊗ f ↦ r • (1 ⊗ f)` is an isomorphism from
the base change of the centralizer of `S` to the centralizer of the base change of `S`. -/
noncomputable def centralizerBaseChangeEquiv {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤) :
    R ⊗[F] centralizer F S ≃ₐ[R] centralizer R (LinearMap.baseChange R '' S) :=
  .ofBijective (centralizerBaseChange R S)
    ⟨centralizerBaseChange_injective, centralizerBaseChange_surjective hs h⟩

@[simp]
theorem centralizerBaseChangeEquiv_apply {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤)
    (t : R ⊗[F] centralizer F S) :
    centralizerBaseChangeEquiv hs h t = centralizerBaseChange R S t :=
  (rfl)

end Subalgebra
