/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.TensorProduct.Invariant

/-!
# Semisimple endomorphisms, diagonalization and invariant submodules

Mathlib records that a semisimple endomorphism of a finite-dimensional vector space over an
algebraically closed field is diagonalizable
(`Module.End.IsSemisimple.iSup_eigenspace_eq_top`). This file proves the converse, which needs
neither of those hypotheses: over a commutative ring `R`, an endomorphism of a semisimple
`R`-module whose eigenspaces span is semisimple. As an `R[X]`-module the space is the sum of the
eigenspaces, and on the `μ`-eigenspace `X` acts by the scalar `μ`, so that eigenspace is
semisimple over `R[X]` because it is semisimple over `R`. Over a field every module is
semisimple, so there the eigenspaces spanning is the only hypothesis.

The same decomposition shows that the product of a semisimple endomorphism and a commuting
endomorphism whose eigenspaces span is semisimple. Unlike `Module.End.IsSemisimple.mul_of_commute`
this needs neither a perfect field nor finite dimension.

For a semisimple endomorphism of a finite-dimensional space, each generalized eigenspace is the
eigenspace, so the multiplicity of `μ` as a root of the characteristic polynomial is the dimension
of the `μ`-eigenspace.

For each invariant submodule of a semisimple endomorphism there is a retraction
onto the submodule that commutes with the endomorphism.

## Main results

* `Module.End.IsSemisimple.exists_equivariant_retraction` gives this retraction.
* `Module.End.IsSemisimple.of_baseChange`: an endomorphism of a vector space is semisimple if an
  extension of scalars of it is.
* `Module.End.IsSemisimple.baseChange`: over a perfect field, a semisimple endomorphism stays
  semisimple after an extension of fields.
* `TauCeti.isSemisimple_of_iSup_eigenspace_eq_top`: an endomorphism of a semisimple module whose
  eigenspaces span the module is semisimple.
* `Module.End.IsSemisimple.mul_of_commute_of_iSup_eigenspace_eq_top`: the product of a semisimple
  endomorphism and a commuting diagonalizable one is semisimple.
* `TauCeti.isSemisimple_lmul`: multiplication by a fixed vector on `ι → K`, a diagonal operator,
  is semisimple.
* `Module.End.IsSemisimple.pi`: a finite product of semisimple endomorphisms is semisimple.
* `TauCeti.isSemisimple_of_pow_three_eq_smul`: an endomorphism with `f³ = c f`, `c ≠ 0`, is
  semisimple away from characteristic two.
* `Module.End.IsFinitelySemisimple.rootMultiplicity_charpoly`: for a semisimple endomorphism, the
  multiplicity of a root `μ` of the characteristic polynomial is the dimension of the
  `μ`-eigenspace.
* `Module.End.aeval_eq_zero_iff_of_iSup_eigenspace_eq_top`: an endomorphism whose eigenspaces span
  the space is killed by a polynomial exactly when the polynomial vanishes at its eigenvalues.
* `Module.End.IsSemisimple.aeval_eq_zero_iff`: over an algebraically closed field, a semisimple
  endomorphism is killed by a polynomial exactly when the polynomial vanishes at its eigenvalues.
* `Module.End.IsSemisimple.aeval_apply_eq_zero_of_mem_maxGenEigenspace`: for a semisimple
  endomorphism `f` and a polynomial `p`, a vector killed by a power of `p(f)` is killed by `p(f)`.
-/

public section

namespace TauCeti

open Module Polynomial

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]
  {f : End R M}

/-- **A diagonalizable endomorphism is semisimple.** An endomorphism of a semisimple module whose
eigenspaces span the module is semisimple. Over a field the semisimplicity of the module is
automatic, and neither algebraic closure nor finite dimension is needed; the converse
`Module.End.IsSemisimple.iSup_eigenspace_eq_top` is where both enter. -/
theorem isSemisimple_of_iSup_eigenspace_eq_top (hf : ⨆ μ : R, f.eigenspace μ = ⊤) :
    f.IsSemisimple := by
  refine End.isSemisimple_of_iSup_eq_top _ f.eigenspace_mem_invtSubmodule (fun μ ↦ ?_) hf
  -- `f` restricts to the scalar `μ` on its `μ`-eigenspace
  rw [End.restrict_eigenspace, ← Module.algebraMap_end_eq_smul_id,
    ← End.isSemisimple_sub_algebraMap_iff (μ := μ), sub_self]
  exact End.isSemisimple_zero

open Polynomial in
/-- Multiplication by a fixed vector `c : ι → K`, the diagonal operator with entries `c i`, is
semisimple: it is killed by the squarefree polynomial `∏ (X - c i)` over the distinct values. -/
theorem isSemisimple_lmul {K ι : Type*} [Field K] [Finite ι] (c : ι → K) :
    (Algebra.lmul K (ι → K) c).IsSemisimple := by
  classical
  cases nonempty_fintype ι
  refine End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ x ∈ Finset.univ.image c, (X - C x)) ?_ ?_
  · exact (separable_prod_X_sub_C_iff' (f := id).mpr fun _ _ _ _ h ↦ h).squarefree
  · rw [aeval_algHom_apply, map_prod]
    convert map_zero (Algebra.lmul K (ι → K))
    funext j
    rw [Finset.prod_apply, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem c (Finset.mem_univ j)) (by simp)

open Polynomial in
/-- An endomorphism `f` with `f³ = c f` for a nonzero scalar `c` is semisimple when `2 ≠ 0`: it is
killed by the squarefree polynomial `X (X² - c)`. Both hypotheses are needed: `f³ = 0` holds for
nilpotent `f`, and in characteristic two the matrix `[[a, 1], [0, a]]` satisfies `f² = a²` but is
not semisimple. -/
theorem isSemisimple_of_pow_three_eq_smul {K M : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup M] [Module K M] {f : End K M} {c : K} (hc : c ≠ 0) (h : f ^ 3 = c • f) :
    f.IsSemisimple := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := X * (X ^ 2 - C c)) ?_ ?_
  · refine (separable_X.mul (separable_X_pow_sub_C c two_ne_zero hc) ?_).squarefree
    refine ⟨C c⁻¹ * X, -C c⁻¹, ?_⟩
    have hc' : C c⁻¹ * C c = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    linear_combination hc'
  · simp [mul_sub, ← pow_succ', h, Algebra.algebraMap_eq_smul_one]

end TauCeti

namespace Module.End

open Polynomial

/-- A finite product of semisimple endomorphisms acts semisimply on the product module. -/
theorem IsSemisimple.pi {R ι : Type*} [CommRing R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f : ∀ i, Module.End R (M i)) (hf : ∀ i, (f i).IsSemisimple) :
    Module.End.IsSemisimple (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) := by
  let e : (∀ i, M i) ≃ₗ[R] (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.piCongrRight fun i ↦ Module.AEval'.of (f i)
  let ep : Module.AEval' (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) ≃ₗ[R[X]]
      (∀ i, Module.AEval' (f i)) :=
    LinearEquiv.ofAEval _ e fun x ↦ by
      ext i
      simp [e, Module.AEval'.X_smul_of]
  have (i : ι) : IsSemisimpleModule R[X] (Module.AEval' (f i)) := hf i
  exact (ep.isSemisimpleModule_iff).mpr inferInstance

/-- The product of a semisimple endomorphism and a commuting endomorphism whose eigenspaces span is
semisimple, over any field and in any dimension. -/
theorem IsSemisimple.mul_of_commute_of_iSup_eigenspace_eq_top {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f g : End K V} (hf : f.IsSemisimple) (h : Commute f g)
    (hg : ⨆ μ, g.eigenspace μ = ⊤) : (f * g).IsSemisimple := by
  -- On the `μ`-eigenspace of `g` the product is `μ • f`.
  have hm (μ : K) : g.eigenspace μ ∈ f.invtSubmodule :=
    fun v hv ↦ mapsTo_genEigenspace_of_comm h.symm μ 1 hv
  have hr (μ : K) (v : V) (hv : v ∈ g.eigenspace μ) : (f * g) v = μ • f v := by
    rw [mul_apply_eq_comp, mem_eigenspace_iff.mp hv, map_smul]
  have hfg (μ : K) : g.eigenspace μ ∈ (f * g).invtSubmodule := fun v hv ↦ by
    rw [Submodule.mem_comap, hr μ v hv]
    exact Submodule.smul_mem _ _ (hm μ hv)
  refine isSemisimple_of_iSup_eq_top _ hfg (fun μ ↦ ?_) hg
  convert IsSemisimple_smul μ (hf.restrict (hm μ)) using 1
  exact LinearMap.ext fun v ↦ Subtype.ext (hr μ v v.property)

/-- A semisimple endomorphism admits a commuting projection onto every invariant
submodule. Restricting the codomain gives an equivariant retraction. -/
theorem IsSemisimple.exists_equivariant_retraction {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {F : End R M} (hf : F.IsSemisimple)
    {D : Submodule R M} (hd : D ∈ F.invtSubmodule) :
    ∃ π : M →ₗ[R] D, π.comp D.subtype = LinearMap.id ∧
      ∀ x, (π (F x) : M) = F (π x) := by
  obtain ⟨q, hq, h⟩ := isSemisimple_iff.mp hf D hd
  have hc : Commute (D.projection q h) F :=
    (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection h)).mpr
      ⟨by rwa [Submodule.range_projection], by rwa [Submodule.ker_projection]⟩
  exact ⟨D.projectionOnto q h, LinearMap.ext (Submodule.projectionOnto_apply_left h),
    fun x ↦ by
      simpa only [mul_apply_eq_comp, Submodule.coe_projectionOnto_apply] using
        LinearMap.congr_fun hc.eq x⟩

open scoped TensorProduct in
/-- **Semisimplicity descends from an extension of scalars.** An endomorphism `f` of a vector space
over a field `K` is semisimple if its extension of scalars to a nonzero commutative `K`-algebra `L`,
for example a larger field, is semisimple. The dimension may be infinite. -/
theorem IsSemisimple.of_baseChange {K V : Type*} (L : Type*) [Field K] [CommRing L]
    [Nontrivial L] [Algebra K L] [AddCommGroup V] [Module K V] {f : End K V}
    (hf : IsSemisimple (f.baseChange L)) : f.IsSemisimple := by
  refine isSemisimple_iff.mpr fun p hp ↦ ?_
  -- A commuting projection onto `L ⊗ p` descends to a commuting projection `P` onto `p`.
  obtain ⟨Q, hQ, hQf⟩ := hf.exists_equivariant_retraction (p.baseChange_mem_invtSubmodule hp)
  have hproj : LinearMap.IsProj (p.baseChange L) ((p.baseChange L).subtype ∘ₗ Q) :=
    ⟨fun x ↦ (Q x).property, fun x hx ↦ congr(($hQ ⟨x, hx⟩ : L ⊗[K] V))⟩
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨P, hP, hPf⟩ := hproj.exists_isProj_of_baseChange l hl
  have hc : Commute P f :=
    hPf f ((commute_iff_eq _ _).mpr (LinearMap.ext fun x ↦ by simpa using hQf x))
  exact ⟨P.ker, ((LinearMap.IsIdempotentElem.commute_iff hP.isIdempotentElem).mp hc).2, hP.isCompl⟩

open scoped TensorProduct in
/-- **Semisimplicity is preserved by extension of a perfect field**, in any dimension. The converse,
which holds over every field, is `Module.End.IsSemisimple.of_baseChange`. -/
theorem IsSemisimple.baseChange {K V : Type*} [Field K] [PerfectField K]
    [AddCommGroup V] [Module K V] {f : End K V} (hf : f.IsSemisimple) (L : Type*) [Field L]
    [Algebra K L] : IsSemisimple (LinearMap.baseChange L f) := by
  -- `L ⊗ V` is the sum of the images of `L ⊗ p v` for finite-dimensional stable subspaces `p v`.
  choose p hp hfg hv using isLocallyFinite_bot_iff.mp hf.isLocallyFinite
  let i (v : V) := (p v).subtype.baseChange L
  have hi (v : V) : i v ∘ₗ (f.restrict (hp v)).baseChange L = f.baseChange L ∘ₗ i v := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange L) (LinearMap.subtype_comp_restrict (hp v))
  have hr (v : V) : LinearMap.range (i v) ∈ invtSubmodule (f.baseChange L) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, LinearMap.congr_fun (hi v) x⟩
  refine isSemisimple_of_iSup_eq_top _ hr (fun v ↦ ?_) (eq_top_iff.mpr fun x _ ↦ ?_)
  · have : FiniteDimensional K (p v) := .of_fg (hfg v)
    have hs : IsSemisimple ((f.restrict (hp v)).baseChange L) :=
      (hf.restrict (hp v)).map_ringHom (algebraMap K L) (baseChangeHom K L (p v)).toRingHom
        (by ext; simp)
    exact hs.of_surjective (i v).rangeRestrict (i v).surjective_rangeRestrict
      (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hi v) x))
  · induction x using TensorProduct.inductionOn with
    | tmul a v => exact Submodule.mem_iSup_of_mem v ⟨a ⊗ₜ ⟨v, hv v⟩, by simp [i]⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

open Polynomial in
/-- **A diagonalizable endomorphism is killed by exactly the polynomials vanishing at its
eigenvalues**: `p(f)` acts on the `μ`-eigenspace by the scalar `p(μ)`, and the eigenspaces span.
This holds over every domain, and neither algebraic closure nor finite dimension is needed. -/
theorem aeval_eq_zero_iff_of_iSup_eigenspace_eq_top {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [IsTorsionFree R M] {f : End R M}
    (hf : ⨆ μ : R, f.eigenspace μ = ⊤) {p : R[X]} :
    aeval f p = 0 ↔ ∀ μ, f.HasEigenvalue μ → p.IsRoot μ := by
  refine ⟨fun h μ hμ ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hpv := aeval_apply_of_hasEigenvector (p := p) hv
    rw [h, LinearMap.zero_apply] at hpv
    exact (smul_eq_zero.1 hpv.symm).resolve_right hv.2
  have hv : v ∈ ⨆ μ, f.eigenspace μ := hf ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    rw [mem_eigenspace_iff] at hv
    rcases eq_or_ne v 0 with rfl | hv₀
    · simp
    rw [aeval_apply_of_mem_apply_eq_smul hv,
      (h μ (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hv, hv₀⟩)).eq_zero,
      zero_smul, LinearMap.zero_apply]
  | zero => simp
  | add v w _ _ hv hw => simp [hv, hw]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For a semisimple endomorphism, the multiplicity of `μ` as a root of the characteristic
polynomial is the dimension of the `μ`-eigenspace. -/
theorem IsFinitelySemisimple.rootMultiplicity_charpoly {f : End K V}
    (hf : f.IsFinitelySemisimple) (μ : K) :
    f.charpoly.rootMultiplicity μ = finrank K (f.eigenspace μ) := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq, hf.maxGenEigenspace_eq_eigenspace]

open Polynomial in
/-- **A semisimple endomorphism is killed by exactly the polynomials vanishing at its
eigenvalues**, over an algebraically closed field: such an endomorphism is diagonalizable, and
`p(f)` acts on the `μ`-eigenspace by the scalar `p(μ)`. -/
theorem IsSemisimple.aeval_eq_zero_iff [IsAlgClosed K] {f : End K V} (hf : f.IsSemisimple)
    {p : K[X]} : aeval f p = 0 ↔ ∀ μ, f.HasEigenvalue μ → p.IsRoot μ :=
  aeval_eq_zero_iff_of_iSup_eigenspace_eq_top hf.iSup_eigenspace_eq_top

open Polynomial in
/-- For a semisimple endomorphism `f` and a polynomial `p`, the endomorphism `p(f)` is semisimple,
so every vector killed by a power of `p(f)` is killed by `p(f)`. -/
theorem IsSemisimple.aeval_apply_eq_zero_of_mem_maxGenEigenspace {f : End K V}
    (hf : f.IsSemisimple) {p : K[X]} {v : V} (hv : v ∈ (aeval f p).maxGenEigenspace 0) :
    aeval f p v = 0 := by
  rw [(hf.aeval p).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, mem_eigenspace_iff] at hv
  simpa using hv

end Module.End
