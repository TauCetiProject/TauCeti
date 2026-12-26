/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Form
public import TauCeti.RingTheory.Pullback
import TauCeti.Algebra.Algebra.Subalgebra.CodRestrictBase
import TauCeti.Algebra.Bialgebra.ReducedComul
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Pi

/-!
# The largest form of a Hopf algebra over a subring

Let `K` be an `R`-algebra and `H` a Hopf algebra over `K` with counit `ε`. The elements `x` of `H`
for which `ε(x)` lies in the image of `R` form an `R`-subalgebra of `H`. It is stable under the Hopf
operations, and it contains every other `R`-subalgebra which is stable under them. If `R → K` is
injective, it is the fibre product `H ×_K R`, and as an `R`-module it is `R ⊕ ker ε`, where `ker ε`
is a `K`-module. Except for the stability, `H` can be a bialgebra.

So if `K` is a localization of a domain `R` with `R → K` injective, and `H` is commutative and flat
over `K`, this subalgebra is a Hopf form of `H`: the coordinate ring of an affine group over `R`
with generic fibre `Spec H`. It is not of finite type in general.
Its fibre over an `R`-algebra `k` is trivial as soon as an element of `R` which is invertible in `K`
vanishes in `k`: this element acts on `k ⊗[R] ker ε` both as zero and invertibly.

For `H = ℚ[t, t⁻¹]` and `R = ℤ[1/p]` this is the group `𝔾ₘ^rat` in Scholze's description of the
motivic Galois stack of the residue field; see
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Rational`.

## Main declarations

* `Subalgebra.counitPreimage`: the `R`-subalgebra of the elements of `H` with counit in the image
  of `R`.
* `Subalgebra.counitPreimageCounit`: its counit, with values in `R`.
* `Subalgebra.counitPreimageAlgEquiv`: it is the fibre product `H ×_K R`, for
  injective `R → K`.
* `Subalgebra.counitPreimageLinearEquiv`: it is `R ⊕ ker ε` as an `R`-module, for injective
  `R → K`.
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

variable {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K] [Ring H] [Algebra R H]

section Bialgebra

variable [Bialgebra K H] [IsScalarTower R K H]

/-- The projection `x - ε(x) 1` of `x` to the augmentation ideal has counit in `R`. -/
theorem sub_algebraMap_counit_mem_counitPreimage (x : H) :
    x - algebraMap K H (Coalgebra.counit (R := K) x) ∈ counitPreimage R K H :=
  mem_counitPreimage_of_counit_eq_zero (by simp)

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
/-- The counit of `counitPreimage R K H`, with values in `R`, if `algebraMap R K` is injective. -/
noncomputable def counitPreimageCounit : counitPreimage R K H →ₐ[R] R :=
  (((Bialgebra.counitAlgHom K H).restrictScalars R).comp (counitPreimage R K H).val).codRestrictBase
    fun x ↦ mem_counitPreimage.mp x.property

/-- The counit of `counitPreimage R K H` is the restriction of the counit of `H`. -/
@[simp]
theorem algebraMap_counitPreimageCounit (x : counitPreimage R K H) :
    algebraMap R K (counitPreimageCounit R K H x) = Coalgebra.counit (R := K) (x : H) := by
  rw [counitPreimageCounit]
  exact AlgHom.algebraMap_codRestrictBase _ _ x

variable (R K H) in
/-- **The elements with counit in `R` form the fibre product `H ×_K R`**, the subalgebra of the
pairs `(x, r)` of `H × R` with `ε(x) = r` in `K`, if `algebraMap R K` is injective. -/
noncomputable def counitPreimageAlgEquiv :
    counitPreimage R K H ≃ₐ[R]
      ((Bialgebra.counitAlgHom K H).restrictScalars R).pullback (Algebra.ofId R K) :=
  AlgEquiv.ofBijective
    (AlgHom.pullbackLift _ _ (counitPreimage R K H).val (counitPreimageCounit R K H)
      (AlgHom.ext fun x ↦ (algebraMap_counitPreimageCounit x).symm))
    ⟨fun x y h ↦ Subtype.ext (by simpa using congrArg (fun z ↦ z.val.1) h), fun ⟨(x, r), h⟩ ↦ by
      have h : Coalgebra.counit (R := K) x = algebraMap R K r := AlgHom.mem_pullback_iff.mp h
      refine ⟨⟨x, mem_counitPreimage.mpr (Algebra.mem_bot.mpr ⟨r, h.symm⟩)⟩, Subtype.ext ?_⟩
      rw [AlgHom.coe_pullbackLift_apply]
      exact Prod.ext rfl
        (FaithfulSMul.algebraMap_injective R K ((algebraMap_counitPreimageCounit _).trans h))⟩

/-- The first component of the pair of `x` in the fibre product is `x`. -/
@[simp]
theorem fst_counitPreimageAlgEquiv (x : counitPreimage R K H) :
    (counitPreimageAlgEquiv R K H x : H × R).1 = x :=
  congrArg Prod.fst (AlgHom.coe_pullbackLift_apply _ _ _ x)

/-- The second component of the pair of `x` in the fibre product is the counit of `x`. -/
@[simp]
theorem snd_counitPreimageAlgEquiv (x : counitPreimage R K H) :
    (counitPreimageAlgEquiv R K H x : H × R).2 = counitPreimageCounit R K H x :=
  congrArg Prod.snd (AlgHom.coe_pullbackLift_apply _ _ _ x)

/-- The element of `counitPreimage R K H` of a pair in the fibre product is its first component. -/
@[simp]
theorem coe_counitPreimageAlgEquiv_symm
    (z : ((Bialgebra.counitAlgHom K H).restrictScalars R).pullback (Algebra.ofId R K)) :
    ((counitPreimageAlgEquiv R K H).symm z : H) = (z : H × R).1 := by
  obtain ⟨x, rfl⟩ := (counitPreimageAlgEquiv R K H).surjective z
  rw [AlgEquiv.symm_apply_apply, fst_counitPreimageAlgEquiv]

variable (R K H) in
/-- The linear map `(r, y) ↦ r + y` from `R × ker ε` to `counitPreimage R K H`. -/
private noncomputable def counitPreimageLinearMap :
    (R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) →ₗ[R] counitPreimage R K H :=
  LinearMap.codRestrict (toSubmodule (counitPreimage R K H))
    ((Algebra.linearMap R H).coprod
      ((LinearMap.ker (Coalgebra.counit (R := K) (A := H))).subtype.restrictScalars R))
    fun x ↦ add_mem (Subalgebra.algebraMap_mem (counitPreimage R K H) x.1)
      (mem_counitPreimage_of_counit_eq_zero (LinearMap.mem_ker.mp x.2.property))

omit [FaithfulSMul R K] in
private theorem coe_counitPreimageLinearMap
    (x : R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :
    (counitPreimageLinearMap R K H x : H) = algebraMap R H x.1 + x.2 := by
  rw [counitPreimageLinearMap]
  exact (LinearMap.codRestrict_apply (toSubmodule (counitPreimage R K H)) _ x).trans
    (LinearMap.coprod_apply _ _ x)

omit [FaithfulSMul R K] in
private theorem counit_counitPreimageLinearMap
    (x : R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :
    Coalgebra.counit (R := K) (counitPreimageLinearMap R K H x : H) = algebraMap R K x.1 := by
  rw [coe_counitPreimageLinearMap, map_add, LinearMap.mem_ker.mp x.2.property, add_zero,
    IsScalarTower.algebraMap_apply R K H, Bialgebra.counit_algebraMap]

variable (R K H) in
/-- If `algebraMap R K` is injective, the elements with counit in `R` are the sums of an element of
`R` and an element of the augmentation ideal, in a unique way. -/
noncomputable def counitPreimageLinearEquiv :
    (R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) ≃ₗ[R] counitPreimage R K H :=
  LinearEquiv.ofBijective (counitPreimageLinearMap R K H) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      have h₁ : x.1 = 0 := by
        apply FaithfulSMul.algebraMap_injective R K
        rw [← counit_counitPreimageLinearMap, h, ZeroMemClass.coe_zero, map_zero, map_zero]
      have h₂ := coe_counitPreimageLinearMap x
      rw [h, h₁, ZeroMemClass.coe_zero, map_zero, zero_add] at h₂
      exact Prod.ext h₁ (Subtype.ext h₂.symm)
    · intro x
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (mem_counitPreimage.mp x.property)
      refine ⟨(r, ⟨x - algebraMap R H r, ?_⟩), Subtype.ext ?_⟩
      · rw [LinearMap.mem_ker, map_sub, IsScalarTower.algebraMap_apply R K H,
          Bialgebra.counit_algebraMap, hr, sub_self]
      · rw [coe_counitPreimageLinearMap, add_sub_cancel]

/-- The element of `counitPreimage R K H` with components `r` and `y` is `r + y`. -/
@[simp]
theorem coe_counitPreimageLinearEquiv
    (x : R × LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :
    (counitPreimageLinearEquiv R K H x : H) = algebraMap R H x.1 + x.2 :=
  coe_counitPreimageLinearMap x

/-- The component in `R` of an element of `counitPreimage R K H` is its counit. -/
@[simp]
theorem fst_counitPreimageLinearEquiv_symm (x : counitPreimage R K H) :
    ((counitPreimageLinearEquiv R K H).symm x).1 = counitPreimageCounit R K H x := by
  obtain ⟨y, rfl⟩ := (counitPreimageLinearEquiv R K H).surjective x
  apply FaithfulSMul.algebraMap_injective R K
  rw [LinearEquiv.symm_apply_apply, algebraMap_counitPreimageCounit]
  exact (counit_counitPreimageLinearMap y).symm

/-- The component in the augmentation ideal of an element `x` of `counitPreimage R K H` is
`x - ε(x)`. -/
@[simp]
theorem coe_snd_counitPreimageLinearEquiv_symm (x : counitPreimage R K H) :
    (((counitPreimageLinearEquiv R K H).symm x).2 : H) =
      x - algebraMap K H (Coalgebra.counit (R := K) (x : H)) := by
  have h := coe_counitPreimageLinearEquiv ((counitPreimageLinearEquiv R K H).symm x)
  rw [LinearEquiv.apply_symm_apply, fst_counitPreimageLinearEquiv_symm,
    IsScalarTower.algebraMap_apply R K H, algebraMap_counitPreimageCounit] at h
  exact eq_sub_of_add_eq' h.symm

variable (R K H) in
/-- If `algebraMap R K` is injective, `K` is flat over `R` and `H` is flat over `K`, then the
elements with counit in `R` form a flat `R`-module. -/
theorem flat_counitPreimage [Module.Flat R K] [Module.Flat K H] :
    Module.Flat R (counitPreimage R K H) := by
  have : Module.Flat K (LinearMap.ker (Coalgebra.counit (R := K) (A := H))) :=
    (LinearMap.exact_subtype_ker_map _).flat_left_of_injective_of_surjective
      (Submodule.injective_subtype _) Bialgebra.counit_surjective
  have : Module.Flat R (LinearMap.ker (Coalgebra.counit (R := K) (A := H))) := .trans R K _
  exact .of_linearEquiv (counitPreimageLinearEquiv R K H).symm

/-- **The trivial fibres.** If an element `r` of `R` is invertible in `K` and vanishes in the
`R`-algebra `k`, then the coordinate ring `k ⊗[R] counitPreimage R K H` of the fibre over `k`
is `k`. -/
theorem algebraMap_tensor_counitPreimage_bijective (k : Type*) [CommRing k] [Algebra R k] {r : R}
    (hr : IsUnit (algebraMap R K r)) (hk : algebraMap R k r = 0) :
    Function.Bijective (algebraMap k (k ⊗[R] counitPreimage R K H)) := by
  refine ⟨Function.LeftInverse.injective (g := Algebra.TensorProduct.lift (AlgHom.id k k)
    ((Algebra.ofId R k).comp (counitPreimageCounit R K H)) fun _ _ ↦ .all _ _)
      fun c ↦ by simp, fun t ↦ ?_⟩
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
    have h₀ (z : counitPreimage R K H) : c ⊗ₜ[R] (r • z) = 0 := by
      rw [← TensorProduct.smul_tmul, ← algebraMap_smul k r c, hk, zero_smul,
        TensorProduct.zero_tmul]
    have h₁ : c ⊗ₜ[R] algebraMap R (counitPreimage R K H) s =
        algebraMap k (k ⊗[R] counitPreimage R K H) (c * algebraMap R k s) := by
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      simp
    exact ⟨c * algebraMap R k s, by rw [hy, TensorProduct.tmul_add, h₀, h₁, add_zero]⟩

end FaithfulSMul

end Bialgebra

variable (R K H) in
/-- **The elements with counit in `R` are stable under the Hopf operations**: the comultiplication,
the counit and the antipode of `H` restrict to `counitPreimage R K H`. -/
theorem isStableUnderHopfOps_counitPreimage [HopfAlgebra K H] [IsScalarTower R K H] :
    (counitPreimage R K H).IsStableUnderHopfOps K where
  comul_mem x hx := by
    -- The comultiplication of `x` is `x ⊗ 1 + 1 ⊗ x - ε(x) (1 ⊗ 1)` plus a sum of tensors of two
    -- elements of the augmentation ideal.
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

end Subalgebra
