/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.Grading.IntegerLift
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift

/-!
# Integer lifts of the gradings of type `DA` bimodules

The bordered algebras `A` and `B` of Lipshitz, Ozsváth and Thurston are graded by nonabelian
groups `G_A` and `G_B` with distinguished central elements, and a type `DA` bimodule `^B P_A` by a
set `U` carrying a left action of `G_B` and a right action of `G_A`, written as a left action of
`G_Aᵐᵒᵖ` (`TauCeti.TypeDAStructure.IsGraded`, with `l = λ⁻¹ ∈ G_B` the degree of the
differentials). An **integer lift** of such a grading consists of homomorphisms `φ_A : G_A → ℤ`
and `φ_B : G_B → ℤ` with `φ_B(l) = 1`, together with a map `ψ : U → ℤ` compatible with both
actions, `ψ(h • u) = ψ(u) - φ_B(h)` and `ψ(u · g) = ψ(u) - φ_A(g)`. As for type `D` structures
(`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`), the generator `y` then sits in
cohomological degree `-ψ(gr y)`, and the lifted gradings of the algebras are the coarsenings
along `φ_A` and `φ_B` (`TauCeti.coarsenGrading`). This file proves the lifted degrees of the
operations of graded type `DA` bimodules `P` and of the coefficients of their box tensor products
`P ⊠ N` with type `D` structures, and constructs the `ℤ`-graded `A∞` module structure on the box
tensor product `M ⊠ P` with an `A∞` module, as for the integer lifts of the type `A`, `AA` and `D`
gradings (`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`,
`TauCeti.LowDimTopology.Bordered.Grading.TypeAA.IntegerLift`,
`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`).

* **Lifted degrees of the coefficients.** A homogeneous family of degree `c`
  (`TauCeti.IsHomogeneousFamily`), standing for maps `φ¹_{n+1} : Z ⊗ A^{⊗ n} → B ⊗ Z'`, has its
  entry from `y` to `y'` at inputs of lifted degrees `e₁, …, eₙ` in the lifted degree
  `ψ(gr' y') - ψ(gr y) + e₁ + ⋯ + eₙ + φ_B(c) - n`
  (`TauCeti.IsHomogeneousFamily.coeff_mem_coarsenGrading`). For the operations of a graded
  bimodule, `c = l`, so `δ¹_{n+1}` has cohomological degree `1 - n`
  (`TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`), the degree of the operations of
  an `A∞` bimodule; for morphisms (`c = 1`) and homotopies (`c = l⁻¹`) the shift is `0` and `-1`.
* **The box tensor product `P ⊠ N`.** For an integer lift `ψ_T` of the grading of a type `D`
  structure `N` over `A`, the integer `ψ(u) + ψ_T(t)` descends to the balanced product
  `U ×_{G_A} T` grading `P ⊠ N`, and the coefficients of `P ⊠ N` have the lifted degrees of a
  graded type `D` structure over `B`
  (`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_coarsenGrading`), so the `ℤ`-cochain
  specialization `TauCeti.TypeDStructure.boxCochainComplex` applies to it.
* **The box tensor product `M ⊠ P`.** Let `M` be an `A∞` right module over `B` graded by `Mg` over
  a `G_B`-set `S`, with integer lift `ψ_S`, `ψ_S(h • s) = ψ_S(s) - φ_B(h)`. Its row vectors
  `f : Y → M`, standing for `∑ y, f y ⊗ y`, have total degree `k` for the twisted total grading
  `TauCeti.twistedTotalGrading` of the lifted grading of `M` and the integers `ψ(gr y)`, when every
  `f y` has lifted degree `k + ψ(gr y)`. Along a map `π : S → U → V` with `ψ_V(π s u) = ψ_S(s) -
  ψ(u)`, this is the coarsening along `ψ_V` of the grading of row vectors along `π`
  (`TauCeti.coarsenGrading_boxGradedPartAlong`, in
  `TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`). So the graded `A∞` module `M ⊠ P` over `A`
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`) is integer graded by the twisted total grading
  (`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule`); for the balanced product
  `S ×_{G_B} U`, the integer `ψ_V` is induced by the lifts of `M` and `P`
  (`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`).
* **The `ℤ`-cochain specialization.** Over a ring of characteristic two, when the grading of a
  nonunital DG algebra structure on `A` is contained in the lifted grading of `A` and the grading
  of `M` is an internal direct sum, `M ⊠ P` is a `ℤ`-graded right `A∞` module of the general theory
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule`), with the operations of
  `M ⊠ P` and the twisted total grading. Forgetting its grading gives back `M ⊠ P`
  (`toUngradedAInfinityRightModule_typeABoxToAInfinityRightModule`, in the namespace
  `TauCeti.TypeDAStructure.IsGraded`): the specialization commutes with forgetting the grading.

In `M ⊠ P` the tensor product is taken over the ground ring `R` on the generators of `P`, as in
`TauCeti.LowDimTopology.Bordered.TypeDA.Basic`, so its elements are all the row vectors `Y → M`.
The box tensor product `M ⊠_I P` over the ring of idempotents of `B`
(`TauCeti.TypeDAStructure.typeABoxTensorModule`) is constructed, for a strictly unital `M` and
idempotents that are cycles, without a grading; its grading and its `ℤ`-cochain specialization are
not formalised.

## Main definitions

* `TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule`: in characteristic two, the box
  tensor product `M ⊠ P` of graded structures with integer lifts, as a `ℤ`-graded right `A∞`
  module.

## Main results

* `TauCeti.IsHomogeneousFamily.coeff_mem_coarsenGrading` and
  `TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`: the lifted degrees of the entries of
  homogeneous families and of the operations of graded type `DA` bimodules.
* `TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_coarsenGrading`: the lifted degrees of the
  coefficients of `P ⊠ N`.
* `TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule` and
  `TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`: `M ⊠ P` is integer
  graded by the twisted total grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of type `DA` bimodules and of their box tensor products).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element) and §3.3 (the grading group of the
  bordered algebras and its central element `λ`).
-/

public section

open MulOpposite

namespace TauCeti

/-! ### Lifted degrees of homogeneous families -/

section Coefficients

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U] {Z Z' : Type*}
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (Matrix Z Z' B)}
  {gr : Z → U} {gr' : Z' → U} {l c : GB}

/-- **The lifted degrees of the entries of a homogeneous family.** Let `φ_A : G_A → ℤ` and
`φ_B : G_B → ℤ` be homomorphisms with `φ_B(l) = 1`, and `ψ : U → ℤ` a map with
`ψ(h • u) = ψ(u) - φ_B(h)` and `ψ(u · g) = ψ(u) - φ_A(g)`. For inputs `aᵢ` of lifted degrees
`eᵢ`, the entry from `y` to `y'` of the matrix `φₙ(a₁, …, aₙ)` of a family homogeneous of degree
`c` has lifted degree `ψ(gr' y') - ψ(gr y) + e₁ + ⋯ + eₙ + φ_B(c) - n`. -/
theorem IsHomogeneousFamily.coeff_mem_coarsenGrading (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ}
    (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) {n : ℕ} {e : Fin n → ℤ}
    {a : Fin n → A} (ha : ∀ i, a i ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e i)) (y : Z)
    (y' : Z') :
    φ n a y y' ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr' y') - ψ (gr y) + ∑ i, e i + (φB c).toAdd - n) := by
  -- By multilinearity it suffices to treat homogeneous inputs `a' i ∈ Ag (g i)`.
  refine ((Matrix.entryLinearMap R B y y').compMultilinearMap
    (φ n)).map_mem_of_mem_coarsenGrading ha fun g a' hg ha' ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, Matrix.entryLinearMap_apply]
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φB hψB (hφ.coeff_mem ha') y y'
  rw [hψA] at h
  convert h using 2
  simp [hl, map_list_prod, List.prod_ofFn, toAdd_prod, ← hg]
  ring

namespace TypeDAStructure.IsGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  {P : TypeDAStructure dA dB ιB Y} {gr : Y → U}

/-- **The lifted degrees of the operations of a graded type `DA` bimodule.** For an integer lift
`φ_A`, `φ_B`, `ψ` of the grading of `P`, with `φ_B(l) = 1`, `ψ(h • u) = ψ(u) - φ_B(h)` and
`ψ(u · g) = ψ(u) - φ_A(g)`, the coefficient from `y` to `y'` of `δ¹_{n+1}(y, a₁, …, aₙ)`, for inputs
of lifted degrees `eᵢ`, has lifted degree `ψ(gr y') - ψ(gr y) + e₁ + ⋯ + eₙ + 1 - n`: the
operation `δ¹_{n+1}` has cohomological degree `1 - n`, the generator `y` sitting in degree
`-ψ(gr y)`. -/
theorem coeff_mem_coarsenGrading (hP : P.IsGraded Ag Bg gr l) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ} (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) {n : ℕ} {e : Fin n → ℤ}
    {a : Fin n → A} (ha : ∀ i, a i ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e i)) (y y' : Y) :
    P.coeff n a y y' ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr y') - ψ (gr y) + ∑ i, e i + (1 - n)) := by
  have h := (isGraded_iff_isHomogeneousFamily.mp hP).coeff_mem_coarsenGrading φA φB hl hψB hψA
    ha y y'
  rwa [hl, toAdd_ofAdd, add_sub_assoc] at h

variable {KA : Type*} {ιA : KA → A} {X : Type*} [Fintype X] [DecidableEq X] {T : Type*}
  [MulAction GA T] [SMulCommClass GB GAᵐᵒᵖ U]

/-- **The lifted degrees of the coefficients of `P ⊠ N`.** Let `φ_A`, `φ_B`, `ψ` be an integer
lift of the grading of `P` as in `TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`, with
the actions on `U` commuting and `u · l_A = l • u`, and let `ψ_T : T → ℤ` be an integer lift of the
grading `grN` of a type `D` structure `N` over `A` whose structure map has central degree `l_A`,
`ψ_T(g • t) = ψ_T(t) - φ_A(g)`. Then `ψ(u) + ψ_T(t)` descends to the balanced product
`U ×_{G_A} T` grading `P ⊠ N`
(`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices_bisetProduct`), and the
coefficient of `P ⊠ N` from `y ⊗ x` to `y' ⊗ x'` has lifted degree
`ψ(gr y') + ψ_T(grN x') - (ψ(gr y) + ψ_T(grN x)) + 1`: with these integers, `P ⊠ N` is an
integer-graded type `D` structure over `B`, to which the `ℤ`-cochain specialization of
`TauCeti.TypeDStructure.boxCochainComplex` applies. -/
theorem boxCoeff_mem_coarsenGrading (hP : P.IsGraded Ag Bg gr l) {N : TypeDStructure dA ιA X}
    {lA : Subgroup.center GA} {grN : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hlU : ∀ u : U, op (lA : GA) • u = l • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ} {ψT : T → ℤ} (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
    (hψT : ∀ (g : GA) (t : T), ψT (g • t) = ψT t - (φA g).toAdd) (p q : Y × X) :
    P.boxCoeff N p q ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr q.1) + ψT (grN q.2) - (ψ (gr p.1) + ψT (grN p.2)) + 1) := by
  -- The integer `ψ(u) + ψ_T(t)` is balanced: `ψ(u · g) + ψ_T(t) = ψ(u) + ψ_T(g • t)`.
  let ψV : BisetProduct GA U T → ℤ :=
    BisetProduct.lift (fun u t ↦ ψ u + ψT t) fun g u t ↦ by rw [hψA, hψT]; ring
  have hψV (h : GB) (v : BisetProduct GA U T) : ψV (h • v) = ψV v - (φB h).toAdd := by
    induction v using BisetProduct.ind with
    | h u t =>
      simp only [ψV, BisetProduct.smul_mk, BisetProduct.lift_mk, hψB]
      ring
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φB hψV
    (hP.boxCoeff_mem_homogeneousMatrices_bisetProduct hN hlU) p q
  simpa only [ψV, BisetProduct.lift_mk, hl, toAdd_ofAdd] using h

end TypeDAStructure.IsGraded

end Coefficients

/-! ### The box tensor product `M ⊠ P` -/

namespace TypeDAStructure.IsGraded

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {lA : GA} {lB : GB}
  {S : Type*} [MulAction GB S] {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M} {Mg : S → Submodule R M} [CharP R 2]

/-- **The box tensor product `M ⊠ P` is integer graded.** Let `M ⊠ P` be graded along a map
`π : S → U → V` into a left `G_A`-set as in `TauCeti.TypeDAStructure.IsGraded.typeABoxModule`, let
`φ_A : G_A → ℤ` be a homomorphism with `φ_A(l_A) = 1`, and let `ψ_S : S → ℤ`, `ψ : U → ℤ` and
`ψ_V : V → ℤ` satisfy `ψ_V(g • v) = ψ_V(v) - φ_A(g)` and `ψ_V(π s u) = ψ_S(s) - ψ(u)`. Then the
`A∞` module `M ⊠ P` over `A` is integer graded by the lifted grading of `A` and the twisted total
grading of the row vectors, in which `f` has degree `k` when every `f y` lies in the sum of the
pieces `Mg s` with `ψ_S(s) = k + ψ(gr y)`. -/
theorem isIntGraded_typeABoxModule {V : Type*} [MulAction GA V] {π : S → U → V}
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hπB : ∀ (h : GB) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπA : ∀ (g : GA) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lB • u) = lA⁻¹ • π s u) (φA : GA →* Multiplicative ℤ) (ψS : S → ℤ)
    (ψ : U → ℤ) {ψV : V → ℤ} (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψV : ∀ (g : GA) (v : V), ψV (g • v) = ψV v - (φA g).toAdd)
    (hπψ : ∀ s u, ψV (π s u) = ψS s - ψ u) :
    (P.typeABoxModule Mm hM).IsIntGraded (coarsenGrading Ag fun g ↦ (φA g).toAdd)
      (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)) := by
  rw [← coarsenGrading_boxGradedPartAlong gr ψS ψ hπψ]
  exact (hP.typeABoxModule hMm hM hπB hπA hπl).isIntGraded_coarsenGrading φA ψV hlA hψV

/-- **The box tensor product `M ⊠ P` is integer graded by integer lifts of `M` and `P`.** Let the
actions on `U` commute, with `u · l_A = l_B • u`. Let `φ_A : G_A → ℤ` and `φ_B : G_B → ℤ` be
homomorphisms with `φ_A(l_A) = 1`, `ψ_S : S → ℤ` an integer lift of the grading of `M`,
`ψ_S(h • s) = ψ_S(s) - φ_B(h)`, and `ψ : U → ℤ` an integer lift of the grading of `P`,
`ψ(h • u) = ψ(u) - φ_B(h)` and `ψ(u · g) = ψ(u) - φ_A(g)`. Then `ψ_S(s) - ψ(u)` descends to the
balanced product `S ×_{G_B} U` grading `M ⊠ P`
(`TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`), and `M ⊠ P` is integer graded
by the lifted grading of `A` and the twisted total grading of the row vectors. -/
theorem isIntGraded_typeABoxModule_balancedProduct [SMulCommClass GB GAᵐᵒᵖ U]
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op lA • u = lB • u)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) :
    (P.typeABoxModule Mm hM).IsIntGraded (coarsenGrading Ag fun g ↦ (φA g).toAdd)
      (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)) := by
  -- The integer `ψ_S(s) - ψ(u)` is invariant under `(s, u) ↦ (h • s, h • u)`.
  let ψV : BalancedProduct GB S U → ℤ := Quotient.lift (fun p ↦ ψS p.1 - ψ p.2) <| by
    rintro _ ⟨s, u⟩ ⟨h, rfl⟩
    simp only [Prod.smul_mk, hψS, hψB]
    ring
  have hπψ (s : S) (u : U) : ψV (BalancedProduct.mk GB s u) = ψS s - ψ u := rfl
  refine hP.isIntGraded_typeABoxModule hMm hM BalancedProduct.mk_smul_left
    BalancedProduct.mk_op_smul (fun s u ↦ by rw [← hl, BalancedProduct.mk_op_smul]) φA ψS ψ hlA
    (fun g v ↦ ?_) hπψ
  induction v using BalancedProduct.ind with
  | h s u =>
    rw [← inv_inv g, ← BalancedProduct.mk_op_smul, hπψ, hπψ, hψA, map_inv, toAdd_inv, inv_inv]
    ring

variable [SMulCommClass GB GAᵐᵒᵖ U] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of the box tensor product `M ⊠ P`**, in characteristic two.
Let `φ_A`, `φ_B`, `ψ_S` and `ψ` be integer lifts of the gradings of `M` and `P` as in
`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`. If the grading `𝒜`
of a nonunital DG algebra `(A, dA)` is contained in the lifted grading of `A`,
`𝒜 k ⊆ ⨆_{φ_A(g) = k} Ag g`, and `Mg` is an internal direct sum, then `M ⊠ P` is a `ℤ`-graded
right `A∞` module over the `A∞` algebra of `(A, dA)`, graded by the twisted total grading of the
row vectors and with the operations of `M ⊠ P`
(`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule_grading_piece`,
`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule_m`).

Here `M ⊠ P` is `TauCeti.TypeDAStructure.typeABoxModule`, on all the row vectors `Y → M`, with the
tensor product over the ground ring `R`. The graded version of the box tensor product `M ⊠_I P` over
the idempotents, `TauCeti.TypeDAStructure.typeABoxTensorModule`, is not formalised. -/
noncomputable def typeABoxToAInfinityRightModule (hP : P.IsGraded Ag Bg gr lB)
    (hMm : Mm.IsGraded Bg Mg lB) (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hl : ∀ u : U, op lA • u = lB • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
    (h : IsNonUnitalDGAlgebra 𝒜 dA)
    (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hMg : DirectSum.IsInternal Mg) :
    AInfinityRightModule h.toAInfinityAlgebra (Y → M) :=
  letI : DirectSum.Decomposition (coarsenGrading Mg ψS) :=
    DirectSum.IsInternal.chooseDecomposition _ (by
      simpa only [InternalGrading.coarsen_piece] using
        ((⟨Mg, hMg⟩ : InternalGrading R M S).coarsen ψS).isInternal)
  (P.typeABoxModule Mm hM).toAInfinityRightModule h
    (InternalGrading.ofDecomposition (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)))
    (by
      rw [InternalGrading.ofDecomposition_piece]
      exact (hP.isIntGraded_typeABoxModule_balancedProduct hMm hM hl φA φB ψS ψ hlA hψS hψB
        hψA).of_le h𝒜)

variable (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
  (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op lA • u = lB • u)
  (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
  (hlA : φA lA = Multiplicative.ofAdd 1)
  (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
  (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
  (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
  (h : IsNonUnitalDGAlgebra 𝒜 dA) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hMg : DirectSum.IsInternal Mg)

/-- The degree-`k` piece of the `ℤ`-cochain specialization of `M ⊠ P` consists of the row vectors
`f` with every `f y` in the sum of the pieces `Mg s` with `ψ_S(s) = k + ψ(gr y)`. -/
@[simp]
theorem typeABoxToAInfinityRightModule_grading_piece :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).grading.piece = twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) := by
  rw [typeABoxToAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_grading,
    InternalGrading.ofDecomposition_piece]

/-- The operation `m_{n+1}` of the `ℤ`-cochain specialization of `M ⊠ P` is the operation
`m_{n+1}` of `M ⊠ P`. -/
theorem typeABoxToAInfinityRightModule_m (n : ℕ) (f : Y → M) (a : Fin n → A) :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜 hMg).m (n + 1)
      f a = (P.typeABoxModule Mm hM).act n a f := by
  rw [typeABoxToAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_m]

/-- Forgetting the grading of the `ℤ`-cochain specialization of `M ⊠ P` gives back the `A∞` module
`M ⊠ P`. -/
@[simp]
theorem toUngradedAInfinityRightModule_typeABoxToAInfinityRightModule :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).toUngradedAInfinityRightModule = P.typeABoxModule Mm hM := by
  rw [typeABoxToAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule]

end TypeDAStructure.IsGraded

end TauCeti
