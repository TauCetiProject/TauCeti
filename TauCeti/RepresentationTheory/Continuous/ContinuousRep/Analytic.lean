/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.PolydiscAnalytic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.NumberTheory.Padics.Module

/-!
# Analytic continuous representations in a chart

Let `A` be a complete ultrametric normed commutative `ℤ_p`-algebra, for instance a Banach algebra
over `ℚ_p`, and let `ρ` be a continuous representation of a topological monoid `G` on an
`A`-module `V`. A *chart* is a map `φ : ℤ_pᶥ → G`, typically a homeomorphism onto a compact open
subgroup, such as the coordinates `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d` of a uniform pro-`p` group. The
representation is *analytic of level `h` in the chart `φ`* (`TauCeti.ContinuousRep.IsAnalytic`)
when every matrix coefficient

```text
z ↦ ℓ (ρ (φ z) v),     v ∈ V,  ℓ ∈ Hom_A(V, A),
```

is analytic on the polydiscs `a + pʰℤ_pᶥ` of level `h` in the sense of
`TauCeti.IsPolydiscAnalytic`. A **finite analytic coefficient** of `G` over `A`, in the sense of
Boxer–Pilloni, is a continuous representation on a finite projective `A`-module, with its module
topology, that is analytic in the chart. Present a finite projective `V` as a direct summand of
a finite free module `Aⁿ`: the coordinates of an orbit map `z ↦ ρ (φ z) v` in `Aⁿ` are matrix
coefficients, and every matrix coefficient is an `A`-linear combination of them. So the condition
says that the orbit maps are analytic on the polydiscs of level `h`, for any complete ultrametric
norm on `V` inducing its module topology
(`TauCeti.ContinuousRep.isAnalytic_iff_isPolydiscAnalytic_orbit`). It is enough to check finitely
many matrix coefficients: those of a dual basis
(`TauCeti.ContinuousRep.isAnalytic_iff_of_sum_dual_smul_eq`), or the matrix entries in a basis of
a free module (`TauCeti.ContinuousRep.isAnalytic_iff_toMatrix`).

Increasing the level shrinks the polydiscs on which the expansions are required to converge, so
analyticity of level `h` implies analyticity of every level `k ≥ h`
(`TauCeti.ContinuousRep.IsAnalytic.mono`). Analyticity is preserved by isomorphisms, products,
quotients and restriction along continuous homomorphisms, and by extension of scalars
`B ⊗[A] V` along a continuous map `A → B` of such algebras, for finite projective `V`
(`TauCeti.ContinuousRep.IsAnalytic.baseChange`). The trivial representation is analytic at every
level, and a character line `A(χ)` is analytic exactly when the character `z ↦ χ (φ z)` is
(`TauCeti.ContinuousRep.isAnalytic_ofCharacter_iff`).

The chart and the level are part of the data: a continuous character analytic at some level in a
chart need not be analytic at a coarser level, with larger polydiscs, fixed in advance. For instance
a character of finite order of `ℤ_p` with kernel `pʰℤ_p` is constant on the polydiscs of level `h`,
but is not given by a power series on those of level `h - 1`.

## Main definitions

* `TauCeti.ContinuousRep.IsAnalytic ρ φ h`: the matrix coefficients of `ρ` are analytic of level
  `h` in the chart `φ`.

## Main results

* `TauCeti.ContinuousRep.isAnalytic_iff_of_sum_dual_smul_eq`: the criterion on a dual basis.
* `TauCeti.ContinuousRep.isAnalytic_iff_toMatrix`: the criterion on the matrix entries in a basis.
* `TauCeti.ContinuousRep.isAnalytic_iff_isPolydiscAnalytic_orbit`,
  `TauCeti.ContinuousRep.isAnalytic_of_isPolydiscAnalytic_orbit`: the criterion on orbit maps.
* `TauCeti.ContinuousRep.IsAnalytic.mono`: restriction to the smaller polydiscs of a finer level.
* `TauCeti.ContinuousRep.isAnalytic_trivial`,
  `TauCeti.ContinuousRep.isAnalytic_ofCharacter_iff`: the trivial representation and the lines of
  characters.
* `TauCeti.ContinuousRep.Iso.isAnalytic_iff`, `TauCeti.ContinuousRep.isAnalytic_prod_iff`,
  `TauCeti.ContinuousRep.IsAnalytic.quotient`, `TauCeti.ContinuousRep.isAnalytic_res_iff`:
  isomorphisms, products, quotients and restriction.
* `TauCeti.ContinuousRep.IsAnalytic.baseChange`: extension of scalars.

## References

* G. Boxer, V. Pilloni, *Higher Coleman theory*, §§6.1–6.2.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace ContinuousRep

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {G : Type*} [Monoid G] [TopologicalSpace G]
  {A : Type*} [NormedCommRing A] [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] [IsUltrametricDist A]
  [CompleteSpace A]
  {V W : Type*} [AddCommMonoid V] [Module A V] [TopologicalSpace V]
  [AddCommMonoid W] [Module A W] [TopologicalSpace W]
  {ρ : ContinuousRep G A V} {φ : (ι → ℤ_[p]) → G} {h : ℕ}

variable (ρ φ h) in
/-- A continuous representation `ρ` of `G` on an `A`-module `V` is **analytic of level `h` in the
chart `φ : ℤ_pᶥ → G`** when each of its matrix coefficients `z ↦ ℓ (ρ (φ z) v)`, for `v ∈ V` and
`ℓ` an `A`-linear functional on `V`, is analytic on the polydiscs of level `h` of `ℤ_pᶥ`. -/
def IsAnalytic : Prop :=
  ∀ (ℓ : Module.Dual A V) (v : V), IsPolydiscAnalytic h fun z ↦ ℓ (ρ (φ z) v)

/-- A representation is analytic of level `h` in the chart `φ` exactly when all its matrix
coefficients are analytic at level `h`. -/
theorem isAnalytic_iff :
    ρ.IsAnalytic φ h ↔
      ∀ (ℓ : Module.Dual A V) (v : V), IsPolydiscAnalytic h fun z ↦ ℓ (ρ (φ z) v) :=
  Iff.rfl

/-- Every matrix coefficient of an analytic representation is analytic. -/
theorem IsAnalytic.isPolydiscAnalytic (hρ : ρ.IsAnalytic φ h) (ℓ : Module.Dual A V) (v : V) :
    IsPolydiscAnalytic h fun z ↦ ℓ (ρ (φ z) v) :=
  hρ ℓ v

/-- **The dual basis criterion.** If `x = ∑ⱼ ψⱼ(x) • bⱼ` for every `x ∈ V`, as for a dual basis
of a finite projective module (`TauCeti.exists_sum_dual_smul_eq`), then `ρ` is analytic of
level `h` exactly when the finitely many matrix coefficients `z ↦ ψᵢ (ρ (φ z) bⱼ)` are. -/
theorem isAnalytic_iff_of_sum_dual_smul_eq {κ : Type*} [Fintype κ] {b : κ → V}
    {ψ : κ → Module.Dual A V} (hb : ∀ x, ∑ j, ψ j x • b j = x) :
    ρ.IsAnalytic φ h ↔ ∀ i j, IsPolydiscAnalytic h fun z ↦ ψ i (ρ (φ z) (b j)) := by
  refine ⟨fun hρ i j ↦ hρ (ψ i) (b j), fun hρ ℓ v ↦ ?_⟩
  -- Expand `v`, and then each `ρ (φ z) (b j)`, in the dual basis.
  have key : (fun z ↦ ℓ (ρ (φ z) v)) =
      ∑ j, ∑ i, (ψ j v * ℓ (b i)) • fun z ↦ ψ i (ρ (φ z) (b j)) := by
    funext z
    conv_lhs => rw [← hb v]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← hb (ρ (φ z) (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [key]
  exact IsPolydiscAnalytic.sum fun j _ ↦ IsPolydiscAnalytic.sum fun i _ ↦ (hρ i j).const_smul _

/-- **The matrix criterion.** On a free module with a finite basis `b`, a representation is
analytic of level `h` exactly when the entries of the matrices of the operators `ρ (φ z)` in the
basis `b` are analytic functions of `z`. -/
theorem isAnalytic_iff_toMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ A V) :
    ρ.IsAnalytic φ h ↔
      ∀ i j, IsPolydiscAnalytic h fun z ↦ LinearMap.toMatrix b b (ρ (φ z)) i j := by
  simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
    isAnalytic_iff_of_sum_dual_smul_eq (ρ := ρ) (φ := φ) (h := h) (ψ := b.coord) b.sum_repr

section OrbitMap

variable {V : Type*} [NormedAddCommGroup V] [Module A V] [Module ℤ_[p] V] [IsBoundedSMul ℤ_[p] V]
  [IsUltrametricDist V] [CompleteSpace V] [IsModuleTopology A V] {ρ : ContinuousRep G A V}

/-- Let `V` carry a complete ultrametric norm that induces its module topology. If the orbit maps
`z ↦ ρ (φ z) v` are analytic of level `h` as `V`-valued functions, then `ρ` is analytic of level
`h`: every `A`-linear functional on `V` is continuous. -/
theorem isAnalytic_of_isPolydiscAnalytic_orbit
    (hρ : ∀ v, IsPolydiscAnalytic h fun z ↦ ρ (φ z) v) : ρ.IsAnalytic φ h := by
  intro ℓ v
  -- The functional `ℓ` is continuous and additive, hence a continuous `ℤ_p`-linear map.
  let u : V →L[ℤ_[p]] A := ℓ.toAddMonoidHom.toPadicIntLinearMap p
    (by simpa using IsModuleTopology.continuous_of_linearMap ℓ)
  simpa [u, Function.comp_def] using (hρ v).continuousLinearMap_comp u

/-- **The orbit map criterion.** Let `V` be a finite projective `A`-module with a complete
ultrametric norm that induces its module topology. Then `ρ` is analytic of level `h` exactly when
its orbit maps `z ↦ ρ (φ z) v` are analytic of level `h` as `V`-valued functions. -/
theorem isAnalytic_iff_isPolydiscAnalytic_orbit [Module.Finite A V] [Module.Projective A V] :
    ρ.IsAnalytic φ h ↔ ∀ v, IsPolydiscAnalytic h fun z ↦ ρ (φ z) v := by
  refine ⟨fun hρ v ↦ ?_, isAnalytic_of_isPolydiscAnalytic_orbit⟩
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := V)
  -- The map `a ↦ a • b j` is continuous and additive, hence a continuous `ℤ_p`-linear map.
  let u (j : Fin n) : A →L[ℤ_[p]] V :=
    (LinearMap.toSpanSingleton A V (b j)).toAddMonoidHom.toPadicIntLinearMap p <| by
      simpa using IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton A V (b j))
  -- Expand the orbit map in the dual basis.
  have key : (fun z ↦ ρ (φ z) v) = ∑ j, u j ∘ fun z ↦ ψ j (ρ (φ z) v) := by
    funext z
    conv_lhs => rw [← hb (ρ (φ z) v)]
    simp [u]
  rw [key]
  exact IsPolydiscAnalytic.sum fun j _ ↦ (hρ (ψ j) v).continuousLinearMap_comp (u j)

end OrbitMap

/-- **Restriction to smaller polydiscs.** A representation analytic of level `h` is analytic of
every level `k ≥ h`. -/
theorem IsAnalytic.mono (hρ : ρ.IsAnalytic φ h) {k : ℕ} (hhk : h ≤ k) : ρ.IsAnalytic φ k :=
  fun ℓ v ↦ (hρ ℓ v).mono hhk

variable (G A V φ h) in
/-- The trivial representation is analytic at every level, in every chart: its matrix
coefficients are constant. -/
@[simp]
theorem isAnalytic_trivial : (trivial G A V).IsAnalytic φ h :=
  fun ℓ v ↦ by simpa only [trivial_apply] using isPolydiscAnalytic_const (ℓ v)

/-- **Analytic character lines.** The line `A(χ)` of a continuous character `χ : G → Aˣ` is
analytic of level `h` in the chart `φ` exactly when the function `z ↦ χ (φ z)` is analytic on the
polydiscs of level `h`. -/
@[simp]
theorem isAnalytic_ofCharacter_iff (χ : G →ₜ* Aˣ) :
    (ofCharacter χ).IsAnalytic φ h ↔ IsPolydiscAnalytic h fun z ↦ (χ (φ z) : A) := by
  refine ⟨fun hχ ↦ by simpa using hχ LinearMap.id 1, fun hχ ℓ a ↦ ?_⟩
  -- A functional on the line is multiplication by its value at `1`.
  have hℓ (x : A) : ℓ x = x * ℓ 1 := by simpa using ℓ.map_smul x 1
  have key : (fun z ↦ ℓ (ofCharacter χ (φ z) a)) = (a * ℓ 1) • fun z ↦ (χ (φ z) : A) := by
    funext z
    rw [ofCharacter_apply, hℓ, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact hχ.const_smul _

/-- An isomorphism of continuous representations carries analytic representations to analytic
representations. -/
theorem IsAnalytic.of_iso {σ : ContinuousRep G A W} (e : Iso ρ σ) (hρ : ρ.IsAnalytic φ h) :
    σ.IsAnalytic φ h := by
  intro ℓ w
  have key : (fun z ↦ ℓ (σ (φ z) w)) =
      fun z ↦ (ℓ ∘ₗ (e.toContinuousLinearEquiv : V →ₗ[A] W)) (ρ (φ z) (e.symm w)) := by
    funext z
    simp [e.isIntertwining]
  rw [key]
  exact hρ _ _

/-- **Isomorphism invariance.** Isomorphic continuous representations are analytic of the same
levels in the same charts. -/
theorem Iso.isAnalytic_iff {σ : ContinuousRep G A W} (e : Iso ρ σ) :
    ρ.IsAnalytic φ h ↔ σ.IsAnalytic φ h :=
  ⟨IsAnalytic.of_iso e, IsAnalytic.of_iso e.symm⟩

/-- **Products.** The product of two continuous representations is analytic of level `h` exactly
when both factors are. -/
@[simp]
theorem isAnalytic_prod_iff {σ : ContinuousRep G A W} :
    (ρ.prod σ).IsAnalytic φ h ↔ ρ.IsAnalytic φ h ∧ σ.IsAnalytic φ h := by
  refine ⟨fun hρσ ↦ ⟨fun ℓ v ↦ ?_, fun ℓ w ↦ ?_⟩, fun ⟨hρ, hσ⟩ ℓ x ↦ ?_⟩
  · simpa using hρσ (ℓ ∘ₗ LinearMap.fst A V W) (v, 0)
  · simpa using hρσ (ℓ ∘ₗ LinearMap.snd A V W) (0, w)
  · -- A functional on `V × W` is the sum of its restrictions to the two factors.
    have key : (fun z ↦ ℓ (ρ.prod σ (φ z) x)) = (fun z ↦ (ℓ ∘ₗ LinearMap.inl A V W) (ρ (φ z) x.1)) +
        fun z ↦ (ℓ ∘ₗ LinearMap.inr A V W) (σ (φ z) x.2) := by
      funext z
      simp [← map_add]
    rw [key]
    exact (hρ _ _).add (hσ _ _)

/-- **Restriction.** The restriction of `ρ` along a continuous homomorphism `ψ : G' → G` is
analytic of level `h` in the chart `φ` of `G'` exactly when `ρ` is analytic of level `h` in the
chart `ψ ∘ φ` of `G`. -/
@[simp]
theorem isAnalytic_res_iff {G' : Type*} [Monoid G'] [TopologicalSpace G'] (ψ : G' →ₜ* G)
    {φ : (ι → ℤ_[p]) → G'} : (ρ.res ψ).IsAnalytic φ h ↔ ρ.IsAnalytic (ψ ∘ φ) h := by
  simp only [IsAnalytic, res_apply, Function.comp_apply]

section Quotient

variable {V : Type*} [AddCommGroup V] [Module A V] [TopologicalSpace V] [ContinuousAdd V]
  {ρ : ContinuousRep G A V}

/-- **Quotients.** The quotient of an analytic representation by an invariant submodule is
analytic of the same level: a functional on the quotient is a functional on `V`. -/
theorem IsAnalytic.quotient (hρ : ρ.IsAnalytic φ h) (U : Submodule A V)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) : (ρ.quotient U hU).IsAnalytic φ h := by
  intro ℓ v
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U v
  simpa using hρ (ℓ ∘ₗ U.mkQ) v

end Quotient

section BaseChange

variable [IsModuleTopology A V] [Module.Finite A V] [Module.Projective A V]
  (B : Type*) [NormedCommRing B] [Algebra ℤ_[p] B] [IsBoundedSMul ℤ_[p] B] [IsUltrametricDist B]
  [CompleteSpace B] [Algebra A B] [ContinuousSMul A B]
  [TopologicalSpace (B ⊗[A] V)] [IsModuleTopology B (B ⊗[A] V)]

/-- **Extension of scalars.** Let `A → B` be a continuous map of complete ultrametric normed
`ℤ_p`-algebras. If `ρ` is a representation on a finite projective `A`-module that is analytic of
level `h` in the chart `φ`, then so is its extension of scalars to `B ⊗[A] V`: in a dual basis its
matrix coefficients are the images in `B` of those of `ρ`. -/
theorem IsAnalytic.baseChange (hρ : ρ.IsAnalytic φ h) : (ρ.baseChange B).IsAnalytic φ h := by
  -- `ℤ_p` acts on `B` through `A`: continuous ring maps out of `ℤ_p` are unique.
  have : IsScalarTower ℤ_[p] A B := .of_algebraMap_eq' <|
    PadicInt.ringHom_ext_of_continuous (continuous_algebraMap ℤ_[p] B)
      ((continuous_algebraMap A B).comp (continuous_algebraMap ℤ_[p] A))
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := V)
  refine (isAnalytic_iff_of_sum_dual_smul_eq (Module.Dual.sum_baseChange_smul_one_tmul hb)).mpr
    fun i j ↦ ?_
  -- The structure map `A → B`, as a continuous `ℤ_p`-linear map.
  let u : A →L[ℤ_[p]] B := ⟨(Algebra.linearMap A B).restrictScalars ℤ_[p],
    by simpa [Algebra.coe_linearMap] using continuous_algebraMap A B⟩
  have key : (fun z ↦ (ψ i).baseChange B (ρ.baseChange B (φ z) ((1 : B) ⊗ₜ[A] b j))) =
      u ∘ fun z ↦ ψ i (ρ (φ z) (b j)) := by
    funext z
    simp [u, Algebra.smul_def]
  rw [key]
  exact (hρ (ψ i) (b j)).continuousLinearMap_comp u

end BaseChange

end ContinuousRep

end TauCeti
