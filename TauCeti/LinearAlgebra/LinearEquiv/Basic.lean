/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Ring.Int.Units
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Elementary linear-equivalence transport

Transport of submodule stability through an intertwining semilinear equivalence.
Symmetry of a linear automorphism agrees with inversion in its group structure, and commutes with
restriction of scalars.
Through a linear equivalence `L : M ≃ₗ[R] M₁ × M₂`, the vectors `L⁻¹ (0, vᵢ)` for a spanning
family `v` of `M₂` span the kernel of `u ↦ (L u).1`.
A ring isomorphism over a common target carries the kernel of one map to the kernel of the other.
Composites of rescaled linear equivalences rescale by the quotient of the factors.
Linear maps conjugate under linear equivalences have linearly equivalent kernels and cokernels,
`LinearMap.kerEquivOfComp` and `LinearMap.cokerEquivOfComp`.
Coordinate relabelling of function modules (`LinearEquiv.funCongrLeft`) is injective in the
coordinate equivalence over a nontrivial target module, and respects multiplication, identity, and
inverses of coordinate permutations (`LinearEquiv.funCongrLeft_mul_symm`,
`LinearEquiv.funCongrLeft_one_symm`, `LinearEquiv.funCongrLeft_inv_symm_cancel`,
`LinearEquiv.funCongrLeft_inv_cancel`).
Every `R`-linear automorphism of a rank-one free `R`-module `ι → R` over a commutative semiring `R`
is scalar multiplication by a unit (`LinearEquiv.exists_eq_smulOfUnit_of_unique`), specializing over
`ℤ` to `LinearMap.id` or `-LinearMap.id` (`LinearEquiv.toLinearMap_eq_id_or_neg_of_unique`).
Conjugating an algebra homomorphism into `Module.End` by `LinearEquiv.conjAlgEquiv` agrees with
pointwise intertwining (`LinearEquiv.conjAlgEquiv_toAlgHom_comp_eq_iff`).
Following the identification of equal submodules by an inclusion is the other inclusion,
`Submodule.subtype_comp_ofEq`.
Index-cast equivalences `LinearEquiv.cast` satisfy generic reflexive, symmetry, and composition
laws (`LinearEquiv.cast_refl`, `LinearEquiv.cast_refl_apply`, `LinearEquiv.cast_symm`,
`LinearEquiv.cast_trans`, `LinearEquiv.cast_cast`). They commute with families of linear maps
(`LinearEquiv.map_cast`) and preserve membership in indexed submodules
(`LinearEquiv.cast_mem_iff`).
Linear maps intertwined by linear equivalences are simultaneously bijective
(`LinearEquiv.bijective_iff_of_comp_eq`).
Every vector is its image under a linear equivalence `e : M ≃ₗ[R] R` times the generator
`e.symm 1` (`LinearEquiv.apply_smul_symm_one`), with a unique such coefficient
(`LinearEquiv.existsUnique_eq_smul_symm_one`).
-/

public section

namespace LinearEquiv

/-- Symmetry of a linear automorphism is its group inverse. -/
theorem symm_eq_inv {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (e : V ≃ₗ[R] V) : e.symm = e⁻¹ := rfl

/-- The inverse of a linear equivalence with restricted scalars is the inverse with restricted
scalars. -/
@[simp]
theorem symm_restrictScalars {R S M M₂ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [AddCommMonoid M₂] [Module R M] [Module R M₂] [Module S M] [Module S M₂]
    [LinearMap.CompatibleSMul M M₂ R S] [LinearMap.CompatibleSMul M₂ M R S] (e : M ≃ₗ[S] M₂) :
    (e.restrictScalars R).symm = e.symm.restrictScalars R :=
  rfl

/-- Transport stability of a mapped submodule through an intertwining semilinear
equivalence. -/
theorem mem_of_preserves_map
    {R S V W : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module S W]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V ≃ₛₗ[σ] W) (p : Submodule R V) (q : Submodule S W)
    (hmap : p.map (e : V →ₛₗ[σ] W) = q) (f : V → V) (g : W → W)
    (hcomm : ∀ x, e (f x) = g (e x))
    (hstable : ∀ {y}, y ∈ q → g y ∈ q)
    {x : V} (hx : x ∈ p) : f x ∈ p := by
  subst hmap
  simpa [← hcomm] using hstable (Submodule.mem_map_of_mem hx)

/-- Through a linear equivalence `L : M ≃ₗ[R] M₁ × M₂`, the vectors `L⁻¹ (0, vᵢ)` for a spanning
family `v` of `M₂` span the kernel of the first component `u ↦ (L u).1`. -/
theorem span_range_symm_inr_eq_ker {R M M₁ M₂ ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (L : M ≃ₗ[R] M₁ × M₂) {v : ι → M₂}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R (Set.range fun i ↦ L.symm (0, v i)) =
      LinearMap.ker (LinearMap.fst R M₁ M₂ ∘ₗ L.toLinearMap) := by
  -- The vectors are the values of `L.symm ∘ inr` on `v`, so they span its range.
  have hspan : Submodule.span R (Set.range fun i ↦ L.symm (0, v i)) =
      LinearMap.range (L.symm.toLinearMap ∘ₗ LinearMap.inr R M₁ M₂) := by
    rw [← Submodule.span_eq (LinearMap.range _), LinearMap.coe_range,
      Submodule.span_range_eq_span_range_comp_of_span_eq_top hv]
    rfl
  -- The range of `L.symm ∘ inr` is the image under `L.symm` of `{0} × M₂ = ker (fst)`.
  rw [hspan, LinearMap.range_comp, LinearMap.range_inr, LinearMap.ker_comp,
    Submodule.map_equiv_eq_comap_symm, L.symm_symm, LinearMap.ker_fst]

/-- If two isomorphisms `M₁` and `M₂` out of a common space are the multiples `c₁` and `c₂` of
isomorphisms `M₁'` and `M₂'`, with `c₂ ≠ 0`, then `M₁ ∘ M₂⁻¹` is the multiple `c₁ / c₂` of
`M₁' ∘ M₂'⁻¹`. -/
theorem apply_symm_eq_div_smul {R A B C : Type*} [Semifield R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] (M₁ M₁' : A ≃ₗ[R] B)
    (M₂ M₂' : A ≃ₗ[R] C) {c₁ c₂ : R} (h₁ : ∀ a, M₁ a = c₁ • M₁' a)
    (h₂ : ∀ a, M₂ a = c₂ • M₂' a) (hc : c₂ ≠ 0) (v : C) :
    M₁ (M₂.symm v) = (c₁ / c₂) • M₁' (M₂'.symm v) := by
  have hv : M₂'.symm v = c₂ • M₂.symm v := by
    rw [symm_apply_eq, map_smul, ← h₂, apply_symm_apply]
  rw [h₁, hv, map_smul, smul_smul, div_mul_cancel₀ _ hc]

/-- Coordinate relabelling of function modules is injective in the coordinate equivalence over a
nontrivial target module. -/
theorem funCongrLeft_injective (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Nontrivial M] {ι κ : Type*} :
    Function.Injective (LinearEquiv.funCongrLeft R M : (κ ≃ ι) → (ι → M) ≃ₗ[R] (κ → M)) := by
  classical
  intro e₁ e₂ h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  ext j
  by_contra hne
  have hj := congrArg (fun f : (ι → M) ≃ₗ[R] (κ → M) ↦ f (Pi.single (e₁ j) m) j) h
  rw [funCongrLeft_apply, funCongrLeft_apply, LinearMap.funLeft_apply, LinearMap.funLeft_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hj
  exact hm hj

section Cast

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

/-- Transporting along a reflexive equality is the identity linear equivalence. -/
@[simp]
theorem cast_refl {i : ι} (h : i = i) :
    LinearEquiv.cast (R := R) (M := M) h = LinearEquiv.refl R (M i) := by
  ext x; rfl

/-- Evaluating a reflexive `LinearEquiv.cast` is the identity. -/
theorem cast_refl_apply {i : ι} (h : i = i) (x : M i) :
    LinearEquiv.cast (R := R) (M := M) h x = x := rfl

/-- Inverting a `LinearEquiv.cast` gives the cast along the symmetric equality. -/
@[simp]
theorem cast_symm {i j : ι} (h : i = j) :
    (LinearEquiv.cast (R := R) (M := M) h).symm =
      LinearEquiv.cast (R := R) (M := M) h.symm := by
  subst h; rfl

/-- Composing two `LinearEquiv.cast` equivalences yields the cast along the transitive equality. -/
@[simp]
theorem cast_trans {i j k : ι} (h₁ : i = j) (h₂ : j = k) :
    (LinearEquiv.cast (R := R) (M := M) h₁).trans
        (LinearEquiv.cast (R := R) (M := M) h₂) =
      LinearEquiv.cast (R := R) (M := M) (h₁.trans h₂) := by
  subst h₁ h₂; rfl

/-- Applying two `LinearEquiv.cast` equivalences in succession collapses to a single cast. -/
theorem cast_cast {i j k : ι} (h₁ : i = j) (h₂ : j = k) (x : M i) :
    LinearEquiv.cast (R := R) (M := M) h₂ (LinearEquiv.cast (R := R) (M := M) h₁ x) =
      LinearEquiv.cast (R := R) (M := M) (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

/-- `LinearEquiv.cast` is independent of the equality proof. -/
theorem cast_congr {i j : ι} (h₁ h₂ : i = j) (x : M i) :
    LinearEquiv.cast (R := R) (M := M) h₁ x = LinearEquiv.cast (R := R) (M := M) h₂ x := rfl

/-- A family of linear maps commutes with transport along an equality of indices. -/
theorem map_cast {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (g : ∀ i, M i →ₗ[R] N i) {i j : ι} (h : i = j) (x : M i) :
    g j (LinearEquiv.cast (R := R) (M := M) h x) =
      LinearEquiv.cast (R := R) (M := N) h (g i x) := by
  subst j
  rfl

/-- Transport along an equality of indices preserves membership in a family of submodules. -/
theorem cast_mem_iff (p : ∀ i, Submodule R (M i)) {i j : ι} (h : i = j) (x : M i) :
    LinearEquiv.cast (R := R) (M := M) h x ∈ p j ↔ x ∈ p i := by
  subst j
  rfl

/-- Casting along the image of an equality agrees with casting in the reindexed family. -/
theorem cast_congrArg {κ : Type*} (f : κ → ι) {i j : κ} (h : i = j) (x : M (f i)) :
    LinearEquiv.cast (R := R) (M := M) (congrArg f h) x =
      LinearEquiv.cast (R := R) (M := fun a => M (f a)) h x := by
  subst j
  rfl

end Cast

section FunCongrLeftPerm

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] {σ : Type*}

/-- Coordinate relabelling along the inverse of a product of permutations factors as the reverse
composite of the individual relabellings. -/
theorem funCongrLeft_mul_symm (a b : Equiv.Perm σ) (v : σ → M) :
    funCongrLeft R M (a * b).symm v =
      funCongrLeft R M a.symm (funCongrLeft R M b.symm v) := by
  rw [Equiv.Perm.mul_def, Equiv.symm_trans, funCongrLeft_comp, trans_apply]

/-- Coordinate relabelling along the inverse of the identity permutation is the identity linear
equivalence. -/
@[simp]
theorem funCongrLeft_one_symm :
    funCongrLeft R M (1 : Equiv.Perm σ).symm = refl R (σ → M) := by
  rw [Equiv.Perm.one_def, Equiv.refl_symm, funCongrLeft_id]

/-- Coordinate relabelling along `a⁻¹.symm` cancels relabelling along `a.symm`. -/
theorem funCongrLeft_inv_symm_cancel (a : Equiv.Perm σ) (v : σ → M) :
    funCongrLeft R M a⁻¹.symm (funCongrLeft R M a.symm v) = v := by
  rw [← funCongrLeft_mul_symm, inv_mul_cancel, funCongrLeft_one_symm, refl_apply]

/-- Coordinate relabelling along `a.symm` cancels relabelling along `a⁻¹.symm`. -/
theorem funCongrLeft_inv_cancel (a : Equiv.Perm σ) (v : σ → M) :
    funCongrLeft R M a.symm (funCongrLeft R M a⁻¹.symm v) = v := by
  rw [← funCongrLeft_mul_symm, mul_inv_cancel, funCongrLeft_one_symm, refl_apply]

end FunCongrLeftPerm

/-- Every `R`-linear automorphism of a rank-one free `R`-module `ι → R` over a commutative semiring
`R` is scalar multiplication by a unit of `R`. -/
theorem exists_eq_smulOfUnit_of_unique {R ι : Type*} [CommSemiring R] [Unique ι]
    (e : (ι → R) ≃ₗ[R] (ι → R)) : ∃ u : Rˣ, e = LinearEquiv.smulOfUnit u := by
  let φ := LinearEquiv.funUnique ι R R
  let e' : R ≃ₗ[R] R := (φ.symm.trans e).trans φ
  obtain ⟨u, hu⟩ := e'.isUnit_apply_one
  refine ⟨u, ?_⟩
  have he' : (e' : R →ₗ[R] R) = ((LinearEquiv.smulOfUnit u : R ≃ₗ[R] R) : R →ₗ[R] R) :=
    LinearMap.ext_ring (by simp [← hu, smulOfUnit, Units.smul_def])
  ext x i
  rw [Unique.eq_default i]
  have hval : e x default = φ (e x) := (congrFun (LinearEquiv.funUnique_apply ι R R) (e x)).symm
  have hx : φ (e x) = e' (φ x) := by simp [e']
  rw [hval, hx]
  simpa [φ, smulOfUnit] using LinearMap.congr_fun he' (φ x)

/-- Every `ℤ`-linear automorphism of `ι → ℤ` (`Unique ι`) is `id` or `-id`. -/
theorem toLinearMap_eq_id_or_neg_of_unique {ι : Type*} [Unique ι] (e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) :
    (e : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)) = LinearMap.id ∨ (e : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)) = -LinearMap.id := by
  obtain ⟨u, rfl⟩ := e.exists_eq_smulOfUnit_of_unique
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    [left; right] <;> exact LinearMap.ext fun x => by simp [smulOfUnit]

/-- Conjugating an algebra homomorphism `φ` into `Module.End S M₁` along `e : M₁ ≃ₗ[S] M₂` equals
`ψ` into `Module.End S M₂` exactly when `e` intertwines `φ a` with `ψ a` for every `a`. -/
theorem conjAlgEquiv_toAlgHom_comp_eq_iff {R S A M₁ M₂ : Type*}
    [CommSemiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [Semiring S] [Module S M₁] [Module S M₂] [SMulCommClass S R M₁] [SMulCommClass S R M₂]
    [SMul R S] [IsScalarTower R S M₁] [IsScalarTower R S M₂]
    [Semiring A] [Algebra R A]
    (e : M₁ ≃ₗ[S] M₂) (φ : A →ₐ[R] Module.End S M₁) (ψ : A →ₐ[R] Module.End S M₂) :
    (e.conjAlgEquiv R).toAlgHom.comp φ = ψ ↔ ∀ a t, e (φ a t) = ψ a (e t) := by
  refine ⟨fun h a t ↦ ?_, fun h ↦ AlgHom.ext fun a ↦ LinearMap.ext fun y ↦ ?_⟩
  · simpa [LinearEquiv.conjAlgEquiv_apply] using
      congrArg (fun f : A →ₐ[R] Module.End S M₂ ↦ f a (e t)) h
  · obtain ⟨t, rfl⟩ := e.surjective y
    simp [LinearEquiv.conjAlgEquiv_apply, h]

/-- If two linear maps are intertwined by linear equivalences, `eR ∘ₗ g = f ∘ₗ eL`, then `f` is
injective if and only if `g` is injective. -/
theorem injective_iff_of_comp_eq {R M₁ M₂ M₃ M₄ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} (eL : M₂ ≃ₗ[R] M₁) (eR : M₄ ≃ₗ[R] M₃)
    (h : eR.toLinearMap.comp g = f.comp eL.toLinearMap) :
    Function.Injective f ↔ Function.Injective g := by
  have hfn : ⇑eR ∘ ⇑g = ⇑f ∘ ⇑eL := by
    rw [← coe_toLinearMap, ← coe_toLinearMap, ← LinearMap.coe_comp, ← LinearMap.coe_comp, h]
  rw [← Function.Injective.of_comp_iff eR.injective g, hfn,
    Function.Injective.of_comp_iff' f eL.bijective]

/-- If two linear maps are intertwined by linear equivalences, `eR ∘ₗ g = f ∘ₗ eL`, then `f` is
bijective if and only if `g` is bijective. -/
theorem bijective_iff_of_comp_eq {R M₁ M₂ M₃ M₄ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} (eL : M₂ ≃ₗ[R] M₁) (eR : M₄ ≃ₗ[R] M₃)
    (h : eR.toLinearMap.comp g = f.comp eL.toLinearMap) :
    Function.Bijective f ↔ Function.Bijective g := by
  have hfn : ⇑eR ∘ ⇑g = ⇑f ∘ ⇑eL := by
    rw [← coe_toLinearMap, ← coe_toLinearMap, ← LinearMap.coe_comp, ← LinearMap.coe_comp, h]
  rw [← Function.Bijective.of_comp_iff' eR.bijective g, hfn,
    Function.Bijective.of_comp_iff f eL.bijective]

/-- Every vector is its image under a linear equivalence `e : M ≃ₗ[R] R` times the generator
`e.symm 1`. -/
@[simp]
theorem apply_smul_symm_one {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] R) (x : M) : e x • e.symm 1 = x := by
  rw [← map_smul, smul_eq_mul, mul_one, symm_apply_apply]

/-- Every vector has a unique coefficient with respect to the generator `e.symm 1` supplied by a
linear equivalence `e : M ≃ₗ[R] R`. -/
theorem existsUnique_eq_smul_symm_one {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] R) (x : M) : ∃! c : R, x = c • e.symm 1 := by
  simpa only [eq_comm] using
    (e.bijective_smul_of_isUnit_apply (x := e.symm 1) (by simp)).existsUnique x

end LinearEquiv

namespace Submodule

/-- Following the identification `p ≃ q` of equal submodules by the inclusion of `q` is the
inclusion of `p`. -/
@[simp]
theorem subtype_comp_ofEq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {p q : Submodule R M} (h : p = q) :
    q.subtype ∘ₗ (LinearEquiv.ofEq p q h).toLinearMap = p.subtype :=
  LinearMap.ext fun x ↦ LinearEquiv.coe_ofEq_apply h x

end Submodule

namespace LinearMap

section ConjugateKernel

variable {R M N M' N' : Type*} [Semiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
variable {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}

/-- Linear maps conjugate under linear equivalences, `e' ∘ f = g ∘ e`, have linearly equivalent
kernels, through `e`. -/
def kerEquivOfComp (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) : f.ker ≃ₗ[R] g.ker :=
  (e.submoduleMap f.ker).trans <| LinearEquiv.ofEq _ _ <| by
    rw [← LinearEquiv.ker_comp e' f, h, ker_comp,
      Submodule.map_comap_eq_of_surjective e.surjective]

@[simp]
lemma coe_kerEquivOfComp_apply (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) (x : f.ker) :
    (kerEquivOfComp e e' h x : M') = e x := by
  rfl

@[simp]
lemma coe_kerEquivOfComp_symm_apply (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) (x : g.ker) :
    ((kerEquivOfComp e e' h).symm x : M) = e.symm x := by
  apply e.injective
  calc
    e ((kerEquivOfComp e e' h).symm x : M) =
        ((kerEquivOfComp e e' h) ((kerEquivOfComp e e' h).symm x) : M') :=
      (coe_kerEquivOfComp_apply e e' h _).symm
    _ = (x : M') := congrArg (fun y : g.ker => (y : M'))
      ((kerEquivOfComp e e' h).apply_symm_apply x)
    _ = e (e.symm x) := (e.apply_symm_apply x).symm

end ConjugateKernel

section Conjugate

variable {R M N M' N' : Type*} [Ring R]
variable [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommMonoid M'] [Module R M'] [AddCommGroup N'] [Module R N']
variable {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}

/-- Linear maps conjugate under linear equivalences, `e' ∘ f = g ∘ e`, have linearly equivalent
cokernels, through `e'`. -/
def cokerEquivOfComp (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) : (N ⧸ f.range) ≃ₗ[R] N' ⧸ g.range :=
  Submodule.Quotient.equiv _ _ e' <| by
    rw [← range_comp, h, range_comp_of_range_eq_top _ (range_eq_top.2 e.surjective)]

@[simp]
lemma cokerEquivOfComp_mk (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) (y : N) :
    cokerEquivOfComp e e' h (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e' y) := by
  rfl

@[simp]
lemma cokerEquivOfComp_symm_mk (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N')
    (h : (e' : N →ₗ[R] N') ∘ₗ f = g ∘ₗ (e : M →ₗ[R] M')) (y : N') :
    (cokerEquivOfComp e e' h).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (e'.symm y) := by
  rw [LinearEquiv.symm_apply_eq, cokerEquivOfComp_mk, e'.apply_symm_apply]

end Conjugate

end LinearMap

namespace RingEquiv

/-- A ring isomorphism over a common target carries the kernel of one map to the kernel of the
other, as a semilinear image. -/
theorem map_ker_toSemilinearEquiv {A B S : Type*} [Semiring A] [Semiring B] [Semiring S]
    (Φ : A ≃+* B) (g : A →+* S) (h : B →+* S)
    (hΦ : ∀ x, h (Φ x) = g x) :
    Submodule.map (Φ.toSemilinearEquiv : A →ₛₗ[(Φ : A →+* B)] B) (RingHom.ker g) =
      RingHom.ker h := by
  have : RingHomInvPair (Φ : A →+* B) (Φ.symm : B →+* A) := .of_ringEquiv Φ
  have : RingHomInvPair (Φ.symm : B →+* A) (Φ : A →+* B) := .of_ringEquiv_symm Φ
  ext y
  rw [Submodule.mem_map_equiv, RingHom.mem_ker, RingHom.mem_ker, ← hΦ]
  exact Iff.of_eq (congrArg (· = 0) (congrArg _ (Φ.apply_symm_apply y)))

end RingEquiv
