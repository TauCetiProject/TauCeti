/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import TauCeti.Algebra.HopfAlgebra.Form
import TauCeti.Algebra.Bialgebra.ReducedComul
import TauCeti.RingTheory.Flat.Pi

/-!
# The largest form of a Hopf algebra over a subring

Let `K` be an `R`-algebra, for instance a localization of `R`, and `H` a Hopf algebra over `K` with
counit `ε`. The elements `x` of `H` with `ε(x) ∈ R` form an `R`-subalgebra of `H`, the fibre product
`H ×_K R`. It is stable under the Hopf operations, and it contains every other `R`-subalgebra which
is stable under them. As an `R`-module it is `R ⊕ ker ε`, and `ker ε` is a `K`-module.

So if `K` is a localization of a domain `R` and `H` is flat over `K`, this subalgebra is a Hopf form
of `H`: an affine group over `R` with generic fibre `Spec H`. It is not of finite type in general.
Its fibre over an `R`-algebra `k` is trivial as soon as an element of `R` which is invertible in `K`
vanishes in `k`: this element acts on `k ⊗[R] ker ε` both as zero and invertibly.

For `H = ℚ[t, t⁻¹]` and `R = ℤ[1/p]` this is the group `𝔾ₘ^rat` in Scholze's description of the
motivic Galois stack of the residue field; see
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Rational`.

## Main declarations

* `Subalgebra.counitPreimage`: the `R`-subalgebra of the elements of `H` with counit in `R`.
* `Subalgebra.counitPreimageAlgEquiv`: it is the fibre product `H ×_K R`.
* `Subalgebra.counitPreimageLinearEquiv`: it is `R ⊕ ker ε` as an `R`-module.
* `Subalgebra.isStableUnderHopfOps_counitPreimage` and
  `Subalgebra.IsStableUnderHopfOps.le_counitPreimage`: it is the largest `R`-subalgebra which is
  stable under the Hopf operations.
* `Subalgebra.flat_counitPreimage` and `Subalgebra.span_counitPreimage`: it is flat over `R` and
  spans `H`, so `Subalgebra.IsStableUnderHopfOps.hopfAlgebra` and
  `Subalgebra.IsStableUnderHopfOps.baseChangeBialgEquiv` apply to it.
* `Subalgebra.algebraMap_tensor_counitPreimage_bijective`: the trivial fibres.

## References

* P. Scholze, *Berkovich motives*, the construction before Proposition 11.6, for the group
  `𝔾ₘ^rat`.
-/

public section

open scoped TensorProduct

namespace Subalgebra

section Semiring

variable (R K H : Type*) [CommSemiring R] [CommSemiring K] [Algebra R K] [Semiring H]
  [Algebra R H]

/-- The `R`-subalgebra of the elements of a bialgebra `H` over `K` whose counit lies in the image
of `R`. -/
noncomputable def counitPreimage [Bialgebra K H] [IsScalarTower R K H] : Subalgebra R H :=
  (⊥ : Subalgebra R K).comap ((Bialgebra.counitAlgHom K H).restrictScalars R)

variable {R K H}

/-- An element lies in `counitPreimage R K H` exactly when its counit lies in the image of `R`. -/
@[simp]
theorem mem_counitPreimage [Bialgebra K H] [IsScalarTower R K H] {x : H} :
    x ∈ counitPreimage R K H ↔ Coalgebra.counit (R := K) x ∈ (⊥ : Subalgebra R K) :=
  Iff.rfl

/-- An element with counit zero has counit in `R`. -/
theorem mem_counitPreimage_of_counit_eq_zero [Bialgebra K H] [IsScalarTower R K H] {x : H}
    (hx : Coalgebra.counit (R := K) x = 0) : x ∈ counitPreimage R K H := by
  rw [mem_counitPreimage, hx]
  exact zero_mem _

/-- A group-like element has counit in `R`. -/
theorem _root_.IsGroupLikeElem.mem_counitPreimage [Bialgebra K H] [IsScalarTower R K H] {x : H}
    (hx : IsGroupLikeElem K x) : x ∈ counitPreimage R K H := by
  rw [Subalgebra.mem_counitPreimage, hx.counit_eq_one]
  exact one_mem _

/-- Every `R`-subalgebra stable under the Hopf operations lies in `counitPreimage R K H`. -/
theorem IsStableUnderHopfOps.le_counitPreimage [HopfAlgebra K H] [IsScalarTower R K H]
    {A : Subalgebra R H} (hA : A.IsStableUnderHopfOps K) : A ≤ counitPreimage R K H :=
  fun _ hx ↦ mem_counitPreimage.mpr (hA.counit_mem hx)

end Semiring

variable {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K] [Ring H] [HopfAlgebra K H]
  [Algebra R H] [IsScalarTower R K H]

/-- The projection `x - ε(x) 1` of `x` to the augmentation ideal has counit in `R`. -/
theorem sub_algebraMap_counit_mem_counitPreimage (x : H) :
    x - algebraMap K H (Coalgebra.counit (R := K) x) ∈ counitPreimage R K H :=
  mem_counitPreimage_of_counit_eq_zero (by simp)

variable (R K H) in
/-- **The elements with counit in `R` are stable under the Hopf operations.** The comultiplication
of `x` is `x ⊗ 1 + 1 ⊗ x - ε(x) (1 ⊗ 1)` plus a sum of tensors of two elements of the augmentation
ideal. -/
theorem isStableUnderHopfOps_counitPreimage : (counitPreimage R K H).IsStableUnderHopfOps K where
  comul_mem x hx := by
    have hp (t : H ⊗[K] H) :
        TensorProduct.map (.id - Algebra.linearMap K H ∘ₗ Coalgebra.counit)
          (.id - Algebra.linearMap K H ∘ₗ Coalgebra.counit) t ∈
            (tensorSquareMap K (counitPreimage R K H)).range := by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul a b =>
        exact tmul_mem_range_tensorSquareMap (sub_algebraMap_counit_mem_counitPreimage a)
          (sub_algebraMap_counit_mem_counitPreimage b)
    have h := hp (Coalgebra.comul x)
    rw [TauCeti.Bialgebra.map_sub_counit_comul, TauCeti.Bialgebra.reducedComul_apply] at h
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (mem_counitPreimage.mp hx)
    rw [← hr, ← IsScalarTower.algebraMap_apply R K (H ⊗[K] H)] at h
    have h₁ := tmul_mem_range_tensorSquareMap (K := K) hx (one_mem (counitPreimage R K H))
    have h₂ := tmul_mem_range_tensorSquareMap (K := K) (one_mem (counitPreimage R K H)) hx
    have h₃ := Subalgebra.algebraMap_mem (tensorSquareMap K (counitPreimage R K H)).range r
    convert sub_mem (add_mem (add_mem h h₂) h₁) h₃ using 1
    abel
  counit_mem _ hx := mem_counitPreimage.mp hx
  antipode_mem x hx := by
    rw [mem_counitPreimage, HopfAlgebra.counit_antipode]
    exact mem_counitPreimage.mp hx

variable (R K H) in
/-- The elements with counit in `R` span `H` over `K`. -/
theorem span_counitPreimage : Submodule.span K (counitPreimage R K H : Set H) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  rw [← sub_add_cancel x (algebraMap K H (Coalgebra.counit (R := K) x)),
    Algebra.algebraMap_eq_smul_one]
  refine add_mem (Submodule.subset_span ?_)
    (Submodule.smul_mem _ _ (Submodule.subset_span (one_mem (counitPreimage R K H))))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact sub_algebraMap_counit_mem_counitPreimage x

section FaithfulSMul

variable [FaithfulSMul R K]

variable (R K H) in
/-- **The elements with counit in `R` form the fibre product `H ×_K R`**, the subalgebra of the
pairs `(x, r)` of `H × R` with `ε(x) = r` in `K`. -/
noncomputable def counitPreimageAlgEquiv :
    counitPreimage R K H ≃ₐ[R]
      AlgHom.equalizer (((Bialgebra.counitAlgHom K H).restrictScalars R).comp (AlgHom.fst R H R))
        ((Algebra.ofId R K).comp (AlgHom.snd R H R)) :=
  AlgEquiv.ofBijective
    (((counitPreimage R K H).val.prod
      (isStableUnderHopfOps_counitPreimage R K H).counitAlgHom).codRestrict _ fun x ↦
        ((isStableUnderHopfOps_counitPreimage R K H).algebraMap_counitAlgHom x).symm)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.1) h), fun ⟨(x, r), h⟩ ↦
      ⟨⟨x, mem_counitPreimage.mpr (Algebra.mem_bot.mpr ⟨r, h.symm⟩)⟩, Subtype.ext (Prod.ext rfl
        (FaithfulSMul.algebraMap_injective R K
          (((isStableUnderHopfOps_counitPreimage R K H).algebraMap_counitAlgHom _).trans h)))⟩⟩

/-- The first component of the pair of `x` in the fibre product is `x`. -/
@[simp]
theorem fst_counitPreimageAlgEquiv (x : counitPreimage R K H) :
    (counitPreimageAlgEquiv R K H x : H × R).1 = x :=
  (rfl)

/-- The second component of the pair of `x` in the fibre product is the counit of `x`. -/
@[simp]
theorem algebraMap_snd_counitPreimageAlgEquiv (x : counitPreimage R K H) :
    algebraMap R K (counitPreimageAlgEquiv R K H x : H × R).2 =
      Coalgebra.counit (R := K) (x : H) :=
  (isStableUnderHopfOps_counitPreimage R K H).algebraMap_counitAlgHom x

variable (R K H) in
/-- The elements with counit in `R` are the sums of an element of `R` and an element of the
augmentation ideal, in a unique way. -/
noncomputable def counitPreimageLinearEquiv :
    (R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) ≃ₗ[R] counitPreimage R K H :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (toSubmodule (counitPreimage R K H))
      ((Algebra.linearMap R H).coprod
        ((LinearMap.ker (Coalgebra.counit (R := K) (A := H))).subtype.restrictScalars R))
      fun x ↦ add_mem (Subalgebra.algebraMap_mem (counitPreimage R K H) x.1)
        (mem_counitPreimage_of_counit_eq_zero (LinearMap.mem_ker.mp x.2.property)))
    (by
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨r, y, hy⟩ h
        have h' : algebraMap R H r + y = 0 := congrArg Subtype.val h
        have hr : r = 0 := by
          apply FaithfulSMul.algebraMap_injective R K
          have := congrArg (Coalgebra.counit (R := K)) h'
          rwa [map_add, LinearMap.mem_ker.mp hy, add_zero, IsScalarTower.algebraMap_apply R K H,
            Bialgebra.counit_algebraMap, map_zero, ← map_zero (algebraMap R K)] at this
        subst hr
        simpa using h'
      · rintro ⟨x, hx⟩
        obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (mem_counitPreimage.mp hx)
        refine ⟨(r, ⟨x - algebraMap R H r, ?_⟩), Subtype.ext (add_sub_cancel _ x)⟩
        rw [LinearMap.mem_ker, map_sub, IsScalarTower.algebraMap_apply R K H,
          Bialgebra.counit_algebraMap, hr, sub_self])

/-- The element of `counitPreimage R K H` with components `r` and `y` is `r + y`. -/
@[simp]
theorem coe_counitPreimageLinearEquiv
    (x : R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :
    (counitPreimageLinearEquiv R K H x : H) = algebraMap R H x.1 + x.2 :=
  (rfl)

variable (R K H) in
/-- The elements with counit in `R` form a flat `R`-module, if `K` is flat over `R` and `H` is flat
over `K`. -/
theorem flat_counitPreimage [Module.Flat R K] [Module.Flat K H] :
    Module.Flat R (counitPreimage R K H) := by
  have : Module.Flat K (LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :=
    .of_retract (LinearMap.ker (Coalgebra.counit (R := K) (A := H))).subtype
      (LinearMap.codRestrict _ (.id - Algebra.linearMap K H ∘ₗ Coalgebra.counit) (by simp))
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        change (x : H) - algebraMap K H (Coalgebra.counit (R := K) (x : H)) = x
        rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero])
  have : Module.Flat R (LinearMap.ker (Coalgebra.counit (R := K) (A := H))) := .trans R K _
  exact .of_linearEquiv (counitPreimageLinearEquiv R K H).symm

/-- **The trivial fibres.** If an element `r` of `R` is invertible in `K` and vanishes in the
`R`-algebra `k`, then the coordinate ring `k ⊗[R] counitPreimage R K H` of the fibre over `k`
is `k`. -/
theorem algebraMap_tensor_counitPreimage_bijective (k : Type*) [CommRing k] [Algebra R k] {r : R}
    (hr : IsUnit (algebraMap R K r)) (hk : algebraMap R k r = 0) :
    Function.Bijective (algebraMap k (k ⊗[R] counitPreimage R K H)) := by
  let ε := (isStableUnderHopfOps_counitPreimage R K H).counitAlgHom
  refine ⟨Function.LeftInverse.injective (g := Algebra.TensorProduct.lift (AlgHom.id k k)
    ((Algebra.ofId R k).comp ε) fun _ _ ↦ .all _ _) fun c ↦ by simp, fun t ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hs, ht
    exact ⟨a + b, map_add _ a b⟩
  | tmul c x =>
    obtain ⟨⟨s, y⟩, rfl⟩ := (counitPreimageLinearEquiv R K H).surjective x
    obtain ⟨u, hu⟩ := hr
    -- The component `y` in the augmentation ideal is divisible by `r`.
    have hy : counitPreimageLinearEquiv R K H (s, y) = algebraMap R _ s +
        r • counitPreimageLinearEquiv R K H (0, (↑u⁻¹ : K) • y) := by
      ext
      simp [← algebraMap_smul K r, ← hu, smul_smul]
    refine ⟨c * algebraMap R k s, ?_⟩
    rw [hy, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← algebraMap_smul k r c, hk,
      zero_smul, TensorProduct.zero_tmul, add_zero,
      Algebra.algebraMap_eq_smul_one (A := counitPreimage R K H), ← TensorProduct.smul_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.smul_def, mul_comm]

end FaithfulSMul

end Subalgebra
