/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA.IntegerLift
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Associativity
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.SecondFactor
import TauCeti.Algebra.DirectSum.Internal

/-!
# The graded box tensor product `M ⊠_I P` over the idempotents

Let `M` be a strictly unital `A∞` right module over `(B, dB)` whose idempotents `ιB k` are cycles,
and `P = ^B P_A` a type `DA` bimodule with generators `Y`, over a ring of characteristic two, such
that `P` is left bounded or the operations of `M` vanish from some arity on. The box tensor product
of bordered Floer homology is `M ⊠_I P`, over the ring of idempotents of `B`
(`TauCeti.TypeDAStructure.typeABoxTensorModule`): the restriction of the `A∞` module `M ⊠ P` on all
the row vectors `Y → M` to those with `m₂(ψ y, ιB (idem y)) = ψ y`. This file grades it.

* **The grading by a `G_A`-set.** When `M` and `P` are graded by sets with actions of the
  nonabelian grading groups of `A` and `B`, `M ⊠ P` is graded by the row vectors of each degree
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`), and `M ⊠_I P` by their traces on it
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxTensorModule`), in particular by the balanced product
  of the grading sets (`TauCeti.TypeDAStructure.IsGraded.typeABoxTensorModule_balancedProduct`).
* **The integer grading.** For a `ℤ`-grading `ℳ` of `M` and integers `ind y`, a row vector of
  `M ⊠_I P` has degree `n` when each `ψ y` has degree `n + ind y`
  (`TauCeti.TypeDAStructure.typeABoxTensorGrading`). When the idempotents act on `M` with degree
  zero, the homogeneous components of a row vector of `M ⊠_I P` are again in `M ⊠_I P`, so this is
  an internal direct sum decomposition
  (`TauCeti.TypeDAStructure.typeABoxTensorGradingDecomposition`). For integer lifts of the gradings
  of `M` and `P`, the module `M ⊠_I P` is integer graded by it
  (`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxTensorModule_balancedProduct`).
* **The `ℤ`-cochain specialization.** So `M ⊠_I P` is a `ℤ`-graded right `A∞` module
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxTensorToAInfinityRightModule`), with the operations of
  `M ⊠_I P`, when the idempotents `ιB k` have degree `1` in the grading group of `B`, as those of
  the bordered algebras do.
* **The graded summand.** When the `ιB k` are idempotent, `M ⊠_I P` is a direct summand of `M ⊠ P`
  by strict morphisms
  (`TauCeti.TypeDAStructure.typeABoxModuleToTypeABoxTensor_comp_typeABoxTensorToTypeABoxModule`).
  The inclusion has degree zero
  (`TauCeti.TypeDAStructure.isIntGraded_typeABoxTensorToTypeABoxModule`), and so does the projection
  when the idempotents act on `M` with degree zero
  (`TauCeti.TypeDAStructure.isIntGraded_typeABoxModuleToTypeABoxTensor`).
* **The unit and associativity laws are graded.** The isomorphism `M ⊠_I [I] ≃ M` with the
  identity bimodule preserves the degrees in the grading set of `M` when the idempotents have degree
  `1` in the grading group
  (`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_mem_iff_mem_submoduleOf_pi`). When the
  idempotents act on `M` with degree zero, it shifts the integer degrees by the constant `c` carried
  by the generators of `[I]`, and so preserves them when `c = 0`
  (`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_mem_iff_mem_typeABoxTensorGrading`). The
  associativity isomorphism `(M ⊠_I P) ⊠_I N ≃ M ⊠_I (P ⊠_I N)` with a type `D` structure `N`
  preserves the integer degrees, where the generator `y ⊗ x` of `P ⊠_I N` carries the integer
  `ind y + indN x` (`TauCeti.TypeDAStructure.typeABoxTensorAssoc_mem_twistedTotalGrading_iff`).

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensorGrading`: the integer grading of `M ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorGradingDecomposition`: it is an internal direct sum.
* `TauCeti.TypeDAStructure.IsGraded.typeABoxTensorToAInfinityRightModule`: in characteristic two,
  the box tensor product `M ⊠_I P` of graded structures with integer lifts, as a `ℤ`-graded right
  `A∞` module.

## Main results

* `TauCeti.TypeDAStructure.IsGraded.typeABoxTensorModule` and
  `TauCeti.TypeDAStructure.IsGraded.typeABoxTensorModule_balancedProduct`: `M ⊠_I P` is graded.
* `TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxTensorModule_balancedProduct`: `M ⊠_I P` is
  integer graded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598),
  Section 2 (box tensor products over the idempotents, and gradings of type `DA` bimodules and of
  their box tensor products).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element) and §3.2 (the ring of idempotents).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  {P : TypeDAStructure dA dB ιB Y} {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M}

/-! ### The grading by a set with a group action -/

section IsGraded

variable {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U] {gr : Y → U} {lA : GA} {lB : GB}
  {S : Type*} [MulAction GB S] {Mg : S → Submodule R M} [DecidableEq Y] [CharP R 2]

/-- **The box tensor product `M ⊠_I P` of graded structures is graded.** Under the hypotheses of
`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`, which grade `M ⊠ P` by a left `G_A`-set `V` along
a map `π : S → U → V`, the `A∞` module `M ⊠_I P` over the idempotents is graded by the row vectors
of each degree that lie in it. -/
theorem IsGraded.typeABoxTensorModule {V : Type*} [MulAction GA V] {π : S → U → V}
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB) (hMu : Mm.IsStrictlyUnital ιB)
    (hι : ∀ k, dB (ιB k) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hπB : ∀ (h : GB) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπA : ∀ (g : GA) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lB • u) = lA⁻¹ • π s u) :
    (P.typeABoxTensorModule hMu hι h).IsGraded Ag
      (fun v ↦ (boxGradedPartAlong Mg π gr v).submoduleOf (P.typeABoxTensor Mm)) lA :=
  (hP.typeABoxModule hMm h hπB hπA hπl).submoduleOf fun n a ψ ↦ by
    rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act]

/-- **The box tensor product `M ⊠_I P` is graded by the balanced product of the grading sets**
`S ×_{G_B} U`, when the actions of `G_B` and `G_A` on `U` commute and `u · l_A = l_B • u`, as
`M ⊠ P` is (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`). -/
theorem IsGraded.typeABoxTensorModule_balancedProduct [SMulCommClass GB GAᵐᵒᵖ U]
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB) (hMu : Mm.IsStrictlyUnital ιB)
    (hι : ∀ k, dB (ιB k) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hl : ∀ u : U, op lA • u = lB • u) :
    (P.typeABoxTensorModule hMu hι h).IsGraded Ag
      (fun v ↦ (boxGradedPart (G := GB) Mg gr v).submoduleOf (P.typeABoxTensor Mm)) lA :=
  (hP.typeABoxModule_balancedProduct hMm h hl).submoduleOf fun n a ψ ↦ by
    rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act]

end IsGraded

/-! ### The integer grading -/

section Grading

variable {ℳ : ℤ → Submodule R M} {ind : Y → ℤ}

variable (P Mm) in
/-- **The integer grading of the box tensor product** `M ⊠_I P` over the idempotents: a row vector
`ψ`, standing for `∑ y, ψ y ⊗ y`, has degree `n` when each `ψ y` has degree `n + ind y` for the
grading `ℳ` of `M`. The generator `y` sits in degree `-ind y`. -/
def typeABoxTensorGrading (ℳ : ℤ → Submodule R M) (ind : Y → ℤ) (n : ℤ) :
    Submodule R (P.typeABoxTensor Mm) :=
  (twistedTotalGrading ℳ ind n).submoduleOf (P.typeABoxTensor Mm)

/-- A row vector of `M ⊠_I P` has degree `n` exactly when it has total degree `n` among all row
vectors. -/
theorem coe_mem_twistedTotalGrading_iff {n : ℤ} {ψ : P.typeABoxTensor Mm} :
    (ψ : Y → M) ∈ twistedTotalGrading ℳ ind n ↔ ψ ∈ P.typeABoxTensorGrading Mm ℳ ind n := by
  rw [typeABoxTensorGrading, Submodule.mem_submoduleOf]

/-- A row vector `ψ` of `M ⊠_I P` has degree `n` when each `ψ y` has degree `n + ind y`. -/
@[simp]
theorem mem_typeABoxTensorGrading_iff {n : ℤ} {ψ : P.typeABoxTensor Mm} :
    ψ ∈ P.typeABoxTensorGrading Mm ℳ ind n ↔ ∀ y, (ψ : Y → M) y ∈ ℳ (n + ind y) := by
  rw [← coe_mem_twistedTotalGrading_iff, mem_twistedTotalGrading_iff]

/-- The projection of the row vectors onto `M ⊠_I P` preserves degrees when the idempotents act on
`M` with degree zero. -/
theorem typeABoxTensorProj_mem_typeABoxTensorGrading [CharP R 2] (hMu : Mm.IsStrictlyUnital ιB)
    (hι : ∀ k, dB (ιB k) = 0) (hidem : ∀ k, IsIdempotentElem (ιB k))
    (hι₀ : ∀ k, LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ ιB k) ℳ ℳ 0) {n : ℤ} {ψ : Y → M}
    (hψ : ψ ∈ twistedTotalGrading ℳ ind n) :
    P.typeABoxTensorProj Mm hMu hι hidem ψ ∈ P.typeABoxTensorGrading Mm ℳ ind n := by
  rw [mem_twistedTotalGrading_iff] at hψ
  rw [mem_typeABoxTensorGrading_iff]
  intro y
  simpa using (hι₀ (P.idem y)).map_mem (hψ y)

/-- When the idempotents act on `M` with degree zero, the homogeneous components of a row vector of
`M ⊠_I P` lie in `M ⊠_I P`. -/
theorem decompose_mem_typeABoxTensor [DirectSum.Decomposition ℳ]
    (hι₀ : ∀ k, LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ ιB k) ℳ ℳ 0) {ψ : Y → M}
    (hψ : ψ ∈ P.typeABoxTensor Mm) (n : ℤ) :
    (DirectSum.decompose (twistedTotalGrading ℳ ind) ψ n : Y → M) ∈ P.typeABoxTensor Mm := by
  -- The row vectors of `M ⊠_I P` are the fixed points of an endomorphism of degree zero.
  let D : (Y → M) →ₗ[R] Y → M :=
    LinearMap.pi fun y ↦ Mm.act 1 (fun _ ↦ ιB (P.idem y)) ∘ₗ LinearMap.proj y
  have hD : LinearMap.IsHomogeneous D (twistedTotalGrading ℳ ind) (twistedTotalGrading ℳ ind) 0 :=
    LinearMap.isHomogeneous_def.mpr fun m φ hφ ↦ by
      rw [mem_twistedTotalGrading_iff] at hφ ⊢
      intro y
      simpa [D] using (hι₀ (P.idem y)).map_mem (hφ y)
  have hfix : D ψ = ψ := funext ((mem_typeABoxTensor_iff P Mm).1 hψ)
  have h := hD.map_decompose n ψ
  rw [hfix, add_zero] at h
  exact (mem_typeABoxTensor_iff P Mm).2 (congrFun h)

/-- When the idempotents act on `M` with degree zero, the integer grading of `M ⊠_I P` is an
internal direct sum decomposition. -/
@[instance_reducible]
noncomputable def typeABoxTensorGradingDecomposition [DirectSum.Decomposition ℳ]
    (hι₀ : ∀ k, LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ ιB k) ℳ ℳ 0) :
    DirectSum.Decomposition (P.typeABoxTensorGrading Mm ℳ ind) :=
  DirectSum.Decomposition.restrict (twistedTotalGrading ℳ ind) _ (P.typeABoxTensor Mm).subtype
    Subtype.val_injective (fun _ _ ↦ coe_mem_twistedTotalGrading_iff.symm)
    fun n ψ ↦ ⟨⟨_, decompose_mem_typeABoxTensor hι₀ ψ.property n⟩, rfl⟩

variable [DecidableEq Y] [CharP R 2] {𝒜 : ℤ → Submodule R A}

/-- If `M ⊠ P` is integer graded by the twisted total grading of its row vectors, then `M ⊠_I P` is
integer graded by `TauCeti.TypeDAStructure.typeABoxTensorGrading`. -/
theorem isIntGraded_typeABoxTensorModule {h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0}
    (hMP : (P.typeABoxModule Mm h).IsIntGraded 𝒜 (twistedTotalGrading ℳ ind))
    (hMu : Mm.IsStrictlyUnital ιB) (hι : ∀ k, dB (ιB k) = 0) :
    (P.typeABoxTensorModule hMu hι h).IsIntGraded 𝒜 (P.typeABoxTensorGrading Mm ℳ ind) :=
  hMP.submoduleOf fun n a ψ ↦ by
    rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act]

variable (hMu : Mm.IsStrictlyUnital ιB) (hι : ∀ k, dB (ιB k) = 0)
  (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)

/-- The inclusion of `M ⊠_I P` into `M ⊠ P` is integer graded. -/
theorem isIntGraded_typeABoxTensorToTypeABoxModule :
    (typeABoxTensorToTypeABoxModule hMu hι h).IsIntGraded 𝒜 (P.typeABoxTensorGrading Mm ℳ ind)
      (twistedTotalGrading ℳ ind) :=
  UngradedAInfinityRightModuleHom.isIntGraded_of_map_add_one_eq_zero
    (typeABoxTensorToTypeABoxModule_map_add_one hMu hι h)
    fun a _ ψ hψ ↦ by rwa [typeABoxTensorToTypeABoxModule_map_zero, coe_mem_twistedTotalGrading_iff]

/-- The projection of `M ⊠ P` onto `M ⊠_I P` is integer graded when the idempotents act on `M` with
degree zero. -/
theorem isIntGraded_typeABoxModuleToTypeABoxTensor (hidem : ∀ k, IsIdempotentElem (ιB k))
    (hι₀ : ∀ k, LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ ιB k) ℳ ℳ 0) :
    (typeABoxModuleToTypeABoxTensor (P := P) hMu hι h hidem).IsIntGraded 𝒜
      (twistedTotalGrading ℳ ind) (P.typeABoxTensorGrading Mm ℳ ind) :=
  UngradedAInfinityRightModuleHom.isIntGraded_of_map_add_one_eq_zero
    (typeABoxModuleToTypeABoxTensor_map_add_one hMu hι h hidem)
    fun a _ ψ hψ ↦ by
      rw [typeABoxModuleToTypeABoxTensor_map_zero]
      exact typeABoxTensorProj_mem_typeABoxTensorGrading hMu hι hidem hι₀ hψ

end Grading

end TypeDAStructure

/-! ### The `ℤ`-cochain specialization -/

namespace TypeDAStructure.IsGraded

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U] [SMulCommClass GB GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {lA : GA} {lB : GB}
  {S : Type*} [MulAction GB S] {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M} {Mg : S → Submodule R M} [CharP R 2]

/-- **The box tensor product `M ⊠_I P` is integer graded by integer lifts of `M` and `P`**, under
the hypotheses of `TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`:
for the lifted grading of `A`, a row vector `f` of `M ⊠_I P` has degree `k` when every `f y` lies in
the sum of the pieces `Mg s` with `ψ_S(s) = k + ψ(gr y)`. -/
theorem isIntGraded_typeABoxTensorModule_balancedProduct
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB) (hMu : Mm.IsStrictlyUnital ιB)
    (hι : ∀ k, dB (ιB k) = 0) (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hl : ∀ u : U, op lA • u = lB • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) :
    (P.typeABoxTensorModule hMu hι hM).IsIntGraded (coarsenGrading Ag fun g ↦ (φA g).toAdd)
      (P.typeABoxTensorGrading Mm (coarsenGrading Mg ψS) (ψ ∘ gr)) :=
  isIntGraded_typeABoxTensorModule
    (hP.isIntGraded_typeABoxModule_balancedProduct hMm hM hl φA φB ψS ψ hlA hψS hψB hψA) hMu hι

variable [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of the box tensor product `M ⊠_I P` over the idempotents**, in
characteristic two. Let `M` be strictly unital, with idempotents `ιB k` of degree `1` that are
cycles, and let `φ_A`, `φ_B`, `ψ_S` and `ψ` be integer lifts of the gradings of `M` and `P` as in
`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`. If the grading `𝒜`
of a nonunital DG algebra `(A, dA)` is contained in the lifted grading of `A`,
`𝒜 k ⊆ ⨆_{φ_A(g) = k} Ag g`, and `Mg` is an internal direct sum, then `M ⊠_I P` is a `ℤ`-graded
right `A∞` module over the `A∞` algebra of `(A, dA)`, graded by
`TauCeti.TypeDAStructure.typeABoxTensorGrading` and with the operations of `M ⊠_I P`
(`TauCeti.TypeDAStructure.IsGraded.typeABoxTensorToAInfinityRightModule_grading_piece`,
`TauCeti.TypeDAStructure.IsGraded.typeABoxTensorToAInfinityRightModule_m`). -/
noncomputable def typeABoxTensorToAInfinityRightModule (hP : P.IsGraded Ag Bg gr lB)
    (hMm : Mm.IsGraded Bg Mg lB) (hMu : Mm.IsStrictlyUnital ιB) (hι : ∀ k, dB (ιB k) = 0)
    (hι₁ : ∀ k, ιB k ∈ Bg 1) (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hl : ∀ u : U, op lA • u = lB • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
    (h : IsNonUnitalDGAlgebra 𝒜 dA)
    (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hMg : DirectSum.IsInternal Mg) :
    AInfinityRightModule h.toAInfinityAlgebra (P.typeABoxTensor Mm) :=
  letI : DirectSum.Decomposition (coarsenGrading Mg ψS) :=
    DirectSum.IsInternal.chooseDecomposition _ (by
      simpa only [InternalGrading.coarsen_piece] using
        ((⟨Mg, hMg⟩ : InternalGrading R M S).coarsen ψS).isInternal)
  letI := typeABoxTensorGradingDecomposition (P := P) (ind := ψ ∘ gr)
    fun k ↦ hMm.isHomogeneous_act_one ψS (hι₁ k)
  (P.typeABoxTensorModule hMu hι hM).toAInfinityRightModule h
    (InternalGrading.ofDecomposition (P.typeABoxTensorGrading Mm (coarsenGrading Mg ψS) (ψ ∘ gr)))
    (by
      rw [InternalGrading.ofDecomposition_piece]
      exact (hP.isIntGraded_typeABoxTensorModule_balancedProduct hMm hMu hι hM hl φA φB ψS ψ hlA hψS
        hψB hψA).of_le h𝒜)

variable (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
  (hMu : Mm.IsStrictlyUnital ιB) (hι : ∀ k, dB (ιB k) = 0) (hι₁ : ∀ k, ιB k ∈ Bg 1)
  (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op lA • u = lB • u)
  (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
  (hlA : φA lA = Multiplicative.ofAdd 1)
  (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
  (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
  (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
  (h : IsNonUnitalDGAlgebra 𝒜 dA) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hMg : DirectSum.IsInternal Mg)

/-- The degree-`k` piece of the `ℤ`-cochain specialization of `M ⊠_I P` consists of the row vectors
`f` of `M ⊠_I P` with every `f y` in the sum of the pieces `Mg s` with `ψ_S(s) = k + ψ(gr y)`. -/
@[simp]
theorem typeABoxTensorToAInfinityRightModule_grading_piece :
    (hP.typeABoxTensorToAInfinityRightModule hMm hMu hι hι₁ hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).grading.piece = P.typeABoxTensorGrading Mm (coarsenGrading Mg ψS) (ψ ∘ gr) := by
  rw [typeABoxTensorToAInfinityRightModule,
    UngradedAInfinityRightModule.toAInfinityRightModule_grading,
    InternalGrading.ofDecomposition_piece]

/-- The operation `m_{n+1}` of the `ℤ`-cochain specialization of `M ⊠_I P` is the operation
`m_{n+1}` of `M ⊠_I P`. -/
theorem typeABoxTensorToAInfinityRightModule_m (n : ℕ) (f : P.typeABoxTensor Mm) (a : Fin n → A) :
    (hP.typeABoxTensorToAInfinityRightModule hMm hMu hι hι₁ hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).m (n + 1) f a = (P.typeABoxTensorModule hMu hι hM).act n a f := by
  rw [typeABoxTensorToAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_m]

/-- Forgetting the grading of the `ℤ`-cochain specialization of `M ⊠_I P` gives back the `A∞` module
`M ⊠_I P`. -/
@[simp]
theorem toUngradedAInfinityRightModule_typeABoxTensorToAInfinityRightModule :
    (hP.typeABoxTensorToAInfinityRightModule hMm hMu hι hι₁ hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).toUngradedAInfinityRightModule = P.typeABoxTensorModule hMu hι hM := by
  rw [typeABoxTensorToAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule]

end TypeDAStructure.IsGraded

namespace TypeDAStructure

/-! ### The unit law -/

section Identity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [CharP R 2] {d : A →ₗ[R] A}
  {K : Type*} [Fintype K] [DecidableEq K] {ι : K → A} {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule d M} (hd : IsUngradedDGAlgebra d) (hι : ∀ k, d (ι k) = 0)
  (hιι : ∀ k, ι k * ι k = ι k) (hsum : ∑ k, ι k = 1) (hMu : Mm.IsStrictlyUnital ι)
  (hιo : ∀ k k', k ≠ k' → ι k * ι k' = 0) (hM1 : ∀ m, Mm.act 1 (fun _ ↦ 1) m = m)

/-- **The unit law `M ⊠_I [I] ≃ M` is graded.** Let the idempotents of `A` have degree `1` and `M`
be graded by `Mg`. The pieces `Submodule.pi Set.univ (fun _ ↦ Mg s)` of row vectors with all
entries in `Mg s` grade `M ⊠ [I]` (`TauCeti.TypeDAStructure.isGraded_typeABoxModule_identity`).
Their traces on `M ⊠_I [I]` correspond under the equivalence to the pieces `Mg s` of `M`. -/
theorem typeABoxTensorIdentityEquiv_mem_iff_mem_submoduleOf_pi {G S : Type*} [Group G]
    [MulAction G S] {Ag : G → Submodule R A} {Mg : S → Submodule R M} {l : G}
    (hMm : Mm.IsGraded Ag Mg l) (hι₁ : ∀ k, ι k ∈ Ag 1) {s : S}
    {ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm} :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMu hιo hM1 ψ ∈ Mg s ↔
      ψ ∈ (Submodule.pi Set.univ fun _ ↦ Mg s).submoduleOf
        ((identity ι hd hι hιι hsum).typeABoxTensor Mm) := by
  rw [typeABoxTensorIdentityEquiv_mem_iff hd hι hιι hsum hMu hιo hM1 fun k m hm ↦ by
    simpa using hMm.act_one_mem (a := fun _ ↦ ι k) (hι₁ k) hm]
  simp [Submodule.mem_pi]

/-- **The unit law `M ⊠_I [I] ≃ M` shifts the integer degrees by a constant** `c`, and so preserves
them when `c = 0`. Let the idempotents act on `M`
with degree zero. When every generator of `[I]` carries the integer `c`, the value at the unit of an
integer lift of the grading of `[I]` by the regular biset, a row vector of `M ⊠_I [I]` has degree
`n` exactly when its image in `M` has degree `n + c`. -/
theorem typeABoxTensorIdentityEquiv_mem_iff_mem_typeABoxTensorGrading {ℳ : ℤ → Submodule R M}
    (hι₀ : ∀ k, LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ ι k) ℳ ℳ 0) {c n : ℤ}
    {ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm} :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMu hιo hM1 ψ ∈ ℳ (n + c) ↔
      ψ ∈ (identity ι hd hι hιι hsum).typeABoxTensorGrading Mm ℳ (fun _ ↦ c) n := by
  rw [typeABoxTensorIdentityEquiv_mem_iff hd hι hιι hsum hMu hιo hM1 fun k m hm ↦ by
    simpa using (hι₀ k).map_mem hm, mem_typeABoxTensorGrading_iff]

end Identity

/-! ### Associativity -/

section Assoc

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [CharP R 2]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {T : Type*} [DecidableEq T] {ιA : T → A}
  {idemA : Y → T} {X : Type*} [Fintype X] [DecidableEq X] {N : TypeDStructure dA ιA X}
  {M : Type*} [AddCommGroup M] [Module R M] {Mm : UngradedAInfinityRightModule dB M}

/-- **Associativity over the idempotents preserves the integer degrees.** Grade `M ⊠_I P` by
`TauCeti.TypeDAStructure.typeABoxTensorGrading` for the integers `ind y`, and let the generators of
`N` carry the integers `indN x`, and the generators `y ⊗ x` of `P ⊠_I N` the integers
`ind y + indN x`, as the integer lifts of the grading of `P ⊠ N` do
(`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_coarsenGrading`). Then a row vector of
`(M ⊠_I P) ⊠_I N` has total degree `n` exactly when its image in `M ⊠_I (P ⊠_I N)` does. -/
theorem typeABoxTensorAssoc_mem_twistedTotalGrading_iff (hMu : Mm.IsStrictlyUnital ιB)
    (hιB : ∀ k, dB (ιB k) = 0) (hMP : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hPu : P.IsStrictlyUnital ιA idemA) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {ℳ : ℤ → Submodule R M} {ind : Y → ℤ}
    {indN : X → ℤ} {n : ℤ} {φ : N.typeABoxTensor (P.typeABoxTensorModule hMu hιB hMP)} :
    (typeABoxTensorAssoc hMu hιB hMP hPu hP hιA hdB h φ :
        {p : Y × X // idemA p.1 = N.idem p.2} → M) ∈
        twistedTotalGrading ℳ (fun p ↦ ind p.val.1 + indN p.val.2) n ↔
      (φ : X → P.typeABoxTensor Mm) ∈
        twistedTotalGrading (P.typeABoxTensorGrading Mm ℳ ind) indN n := by
  have hφ := (mem_typeABoxTensor_typeABoxTensorModule_iff hMu hιB hMP hPu).1 φ.property
  simp only [mem_twistedTotalGrading_iff, mem_typeABoxTensorGrading_iff,
    coe_typeABoxTensorAssoc_apply, Subtype.forall, Prod.forall, add_assoc, add_comm (indN _)]
  refine ⟨fun H x y ↦ ?_, fun H y x _ ↦ H x y⟩
  -- The entries at the generators `y ⊗ x` with different idempotents vanish.
  by_cases hyx : idemA y = N.idem x
  · exact H y x hyx
  · rw [hφ x y hyx]
    exact zero_mem _

end Assoc

end TypeDAStructure

end TauCeti
