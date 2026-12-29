/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Finsupp.Defs
import TauCeti.Data.Finsupp.MapDomain

/-!
# Graded free differential modules as chain complexes

Let `d` be a square-zero endomorphism of the free module `ι →₀ R` on a set `ι` of generators,
graded by `deg : ι → A`, which lowers the degree by one: the coefficient `⟨d i, j⟩` vanishes
unless `deg i = deg j + 1`. Then the free modules on the generators of each degree, with the
components of `d` as differentials, form a chain complex of `R`-modules indexed by `A`
(`LinearMap.finsuppChainComplex`). Morse complexes are of this kind, with the critical points as
generators graded by their index. Unlike `TauCeti.gradedCochainComplex`, a cochain complex indexed
by `ℤ` whose terms are submodules of one module, the terms here are the free modules on the
generators of each degree, as in the based complexes of Morse and Floer theory.

The component of a linear map `φ : (ι →₀ R) → (κ →₀ R)` from degree `n` to degree `m` is `φ`
applied to the chains of degree `n` and restricted to the generators of degree `m`
(`LinearMap.finsuppComponent`). When `φ` sends chains of degree `n` to chains of degree `l`,
components compose (`LinearMap.finsuppComponent_comp`). Hence:

* a degree-preserving linear map commuting with the differentials induces a chain map
  (`LinearMap.finsuppChainComplexHom`);
* a linear map `h` raising the degree by one with `φ = d h + h d + ψ` induces a chain homotopy
  from the chain map of `φ` to that of `ψ` (`LinearMap.finsuppChainComplexHomotopy`).

Graded contractions, and Gaussian elimination in particular, are homotopy equivalences of these
chain complexes: see `TauCeti.Algebra.Homology.Contraction.Linear.ChainComplex`.

## Main definitions

* `LinearMap.finsuppComponent`: the component of a linear map between free modules from one
  degree to another.
* `LinearMap.finsuppChainComplex`: the chain complex of a graded free differential module.
* `LinearMap.finsuppChainComplexHom`: the chain map induced by a degree-preserving linear map.
* `LinearMap.finsuppChainComplexHomotopy`: the chain homotopy induced by a degree-raising map.
-/

public section

open CategoryTheory Finsupp

universe u v w

namespace LinearMap

variable {R : Type u} {ι κ ν : Type v} {A : Type w} [Ring R]

/-! ### Components between degrees -/

section Component

variable (degι : ι → A) (degκ : κ → A)

/-- The **component** of a linear map `φ` between free modules from degree `n` to degree `m`: `φ`
applied to the chains on the generators of degree `n`, restricted to the generators of degree
`m`. -/
noncomputable def finsuppComponent (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) (n m : A) :
    ({i // degι i = n} →₀ R) →ₗ[R] ({j // degκ j = m} →₀ R) :=
  Finsupp.lsubtypeDomain {j | degκ j = m} ∘ₗ φ ∘ₗ Finsupp.lmapDomain R R Subtype.val

variable {degι degκ}

/-- The component of `φ` applied to a chain of degree `n` is `φ` of that chain restricted to the
generators of degree `m`. -/
theorem finsuppComponent_apply_eq_subtypeDomain (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : A}
    (c : {i // degι i = n} →₀ R) :
    finsuppComponent degι degκ φ n m c =
      (φ (c.mapDomain Subtype.val)).subtypeDomain fun j ↦ degκ j = m := by
  rw [finsuppComponent, comp_apply, comp_apply, lmapDomain_apply, lsubtypeDomain_apply]
  -- `Finsupp.lsubtypeDomain` restricts to the subtype `↥{j | degκ j = m}` of the set, which is
  -- `{j // degκ j = m}` by definition of the coercion of a set to a type.
  rfl

/-- The coefficients of the component of `φ` are coefficients of `φ`. -/
@[simp]
theorem finsuppComponent_apply (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : A}
    (c : {i // degι i = n} →₀ R) (j : {j // degκ j = m}) :
    finsuppComponent degι degκ φ n m c j = φ (c.mapDomain Subtype.val) j := by
  rw [finsuppComponent_apply_eq_subtypeDomain, subtypeDomain_apply]

/-- If `φ` sends the chains of degree `n` to chains of degree `l`, then its component from degree
`n` to degree `l` loses nothing: pushed forward to all generators, it is `φ` itself. -/
theorem mapDomain_finsuppComponent (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n l : A}
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j = l)
    (c : {i // degι i = n} →₀ R) :
    (finsuppComponent degι degκ φ n l c).mapDomain Subtype.val = φ (c.mapDomain Subtype.val) := by
  -- Both sides are linear in `c`, so it suffices to compare them on the single generators.
  refine LinearMap.congr_fun (f := lmapDomain R R Subtype.val ∘ₗ finsuppComponent degι degκ φ n l)
    (g := φ ∘ₗ lmapDomain R R Subtype.val) (lhom_ext fun i a ↦ ?_) c
  rw [comp_apply, comp_apply, lmapDomain_apply, lmapDomain_apply,
    finsuppComponent_apply_eq_subtypeDomain, mapDomain_single]
  exact mapDomain_subtypeDomain_of_support_subset _ _ fun j hj ↦
    hφ i j a i.property (mem_support_iff.1 hj)

/-- **Components compose.** If `φ` sends the chains of degree `n` to chains of degree `l`, then
the component of `ψ ∘ φ` from degree `n` to degree `m` is the component of `φ` from `n` to `l`
followed by that of `ψ` from `l` to `m`. -/
theorem finsuppComponent_comp {degν : ν → A} (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (ψ : (κ →₀ R) →ₗ[R] (ν →₀ R)) {n l : A} (m : A)
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j = l) :
    finsuppComponent degι degν (ψ ∘ₗ φ) n m =
      finsuppComponent degκ degν ψ l m ∘ₗ finsuppComponent degι degκ φ n l :=
  LinearMap.ext fun c ↦ Finsupp.ext fun j ↦ by
    simp only [LinearMap.comp_apply, finsuppComponent_apply, mapDomain_finsuppComponent φ hφ]

/-- The component of `φ` from degree `n` to degree `m` vanishes when `φ` sends no generator of
degree `n` to a combination involving a generator of degree `m`. -/
theorem finsuppComponent_eq_zero (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : A}
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j ≠ m) :
    finsuppComponent degι degκ φ n m = 0 :=
  lhom_ext fun i a ↦ Finsupp.ext fun j ↦ by
    rw [finsuppComponent_apply, mapDomain_single, LinearMap.zero_apply, zero_apply]
    by_contra h
    exact hφ i j a i.property h j.property

/-- The component of the identity from a degree to itself is the identity. -/
@[simp]
theorem finsuppComponent_id (n : A) :
    finsuppComponent degι degι (LinearMap.id : (ι →₀ R) →ₗ[R] (ι →₀ R)) n n = LinearMap.id :=
  LinearMap.ext fun c ↦ subtypeDomain_mapDomain_subtype c

@[simp]
theorem finsuppComponent_zero (n m : A) :
    finsuppComponent degι degκ (0 : (ι →₀ R) →ₗ[R] (κ →₀ R)) n m = 0 := by
  rw [finsuppComponent, LinearMap.zero_comp, LinearMap.comp_zero]

@[simp]
theorem finsuppComponent_add (φ ψ : (ι →₀ R) →ₗ[R] (κ →₀ R)) (n m : A) :
    finsuppComponent degι degκ (φ + ψ) n m =
      finsuppComponent degι degκ φ n m + finsuppComponent degι degκ ψ n m := by
  rw [finsuppComponent, finsuppComponent, finsuppComponent, LinearMap.add_comp, LinearMap.comp_add]

end Component

/-! ### The chain complex -/

section ChainComplex

variable [AddRightCancelSemigroup A] [One A] {dι : Module.End R (ι →₀ R)}
  {dκ : Module.End R (κ →₀ R)} {degι : ι → A} {degκ : κ → A}

/-- A map lowering the degree by one sends the chains of degree `n + 1` to chains of degree `n`. -/
private theorem eq_of_lowers {i j : ι} {a : R} {n : A}
    (hdeg : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1)
    (hn : degι i = n + 1) (h : dι (Finsupp.single i a) j ≠ 0) : degι j = n :=
  add_right_cancel ((hdeg i j a h).symm.trans hn)

variable (dι degι) in
/-- **The chain complex of a graded free differential module.** If the square-zero endomorphism
`d` of `ι →₀ R` lowers the degree `deg` of the generators by one, its components are the
differentials of a chain complex of `R`-modules indexed by `A`, whose term in degree `n` is the
free module on the generators of degree `n`. -/
-- The body is exposed so that the terms of the complex compute to the free modules on the
-- generators of each degree, which the statements of `finsuppChainComplex_X` and
-- `finsuppChainComplex_d` need.
@[expose]
noncomputable def finsuppChainComplex
    (hdeg : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1)
    (hd : dι ∘ₗ dι = 0) : ChainComplex (ModuleCat R) A where
  X n := ModuleCat.of R ({i // degι i = n} →₀ R)
  d i j := ModuleCat.ofHom (finsuppComponent degι degι dι i j)
  shape i j hij := by
    rw [finsuppComponent_eq_zero, ModuleCat.ofHom_zero]
    intro i' j' a hi' h hj'
    exact hij (by rw [ComplexShape.down_Rel, ← hi', ← hj', hdeg i' j' a h])
  d_comp_d' i j k hij _ := by
    simp only [ComplexShape.down_Rel] at hij
    rw [← ModuleCat.ofHom_comp, ← finsuppComponent_comp _ _ _ fun i' j' a hi' h ↦
      eq_of_lowers hdeg (hi'.trans hij.symm) h, hd, finsuppComponent_zero, ModuleCat.ofHom_zero]

variable {hdι : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1}
  {hdι' : dι ∘ₗ dι = 0}
  {hdκ : ∀ i j a, dκ (Finsupp.single i a) j ≠ 0 → degκ i = degκ j + 1} {hdκ' : dκ ∘ₗ dκ = 0}

/-- The term of degree `n` of the chain complex of a graded free differential module is the free
module on the generators of degree `n`. -/
@[simp]
theorem finsuppChainComplex_X (n : A) :
    (finsuppChainComplex dι degι hdι hdι').X n = ModuleCat.of R ({i // degι i = n} →₀ R) :=
  (rfl)

/-- The differentials of the chain complex of a graded free differential module are the
components of `d`. -/
theorem finsuppChainComplex_d (i j : A) :
    (finsuppChainComplex dι degι hdι hdι').d i j =
      ModuleCat.ofHom (finsuppComponent degι degι dι i j) :=
  (rfl)

/-- The differential of the chain complex of a graded free differential module from degree `n + 1`
to degree `n`, applied to a chain, is the component of `d` applied to that chain. -/
@[simp]
theorem finsuppChainComplex_d_apply (n : A) (c : {i // degι i = n + 1} →₀ R) :
    ((finsuppChainComplex dι degι hdι hdι').d (n + 1) n).hom c =
      finsuppComponent degι degι dι (n + 1) n c :=
  (rfl)

/-! ### Chain maps and homotopies -/

variable (hdι hdι' hdκ hdκ') in
/-- The **chain map induced** by a degree-preserving linear map `φ` commuting with the
differentials: its component in degree `n` is the component of `φ` from degree `n` to
degree `n`. -/
noncomputable def finsuppChainComplexHom (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hφ : ∀ i j a, φ (Finsupp.single i a) j ≠ 0 → degκ j = degι i) (hcomm : dκ ∘ₗ φ = φ ∘ₗ dι) :
    finsuppChainComplex dι degι hdι hdι' ⟶ finsuppChainComplex dκ degκ hdκ hdκ' where
  f n := ModuleCat.ofHom (finsuppComponent degι degκ φ n n)
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    exact congrArg ModuleCat.ofHom <|
      (finsuppComponent_comp φ dκ j fun i' j' a hi' h ↦ (hφ i' j' a h).trans hi').symm.trans <|
        (congrArg (fun ψ ↦ finsuppComponent degι degκ ψ i j) hcomm).trans <|
          finsuppComponent_comp dι φ j fun i' j' a hi' h ↦ eq_of_lowers hdι (hi'.trans hij.symm) h

theorem finsuppChainComplexHom_f (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hφ : ∀ i j a, φ (Finsupp.single i a) j ≠ 0 → degκ j = degι i) (hcomm : dκ ∘ₗ φ = φ ∘ₗ dι)
    (n : A) :
    (finsuppChainComplexHom hdι hdι' hdκ hdκ' φ hφ hcomm).f n =
      ModuleCat.ofHom (finsuppComponent degι degκ φ n n) :=
  (rfl)

/-- The chain map induced by `φ` sends a chain of degree `n` to the component of `φ` applied to
that chain. -/
@[simp]
theorem finsuppChainComplexHom_f_apply (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hφ : ∀ i j a, φ (Finsupp.single i a) j ≠ 0 → degκ j = degι i) (hcomm : dκ ∘ₗ φ = φ ∘ₗ dι)
    (n : A) (c : {i // degι i = n} →₀ R) :
    ((finsuppChainComplexHom hdι hdι' hdκ hdκ' φ hφ hcomm).f n).hom c =
      finsuppComponent degι degκ φ n n c :=
  (rfl)

/-- The chain map induced by the identity is the identity. -/
theorem finsuppChainComplexHom_id :
    finsuppChainComplexHom hdι hdι' hdι hdι' LinearMap.id
      (fun _ _ _ h ↦ congrArg degι (Finsupp.single_apply_ne_zero.1 h).1) (by simp) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [finsuppChainComplexHom_f, finsuppComponent_id, HomologicalComplex.id_f]
    exact ModuleCat.ofHom_id

/-- The chain map induced by a composite is the composite of the chain maps. -/
theorem finsuppChainComplexHom_comp {degν : ν → A} {dν : Module.End R (ν →₀ R)}
    {hdν : ∀ i j a, dν (Finsupp.single i a) j ≠ 0 → degν i = degν j + 1} {hdν' : dν ∘ₗ dν = 0}
    (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) (ψ : (κ →₀ R) →ₗ[R] (ν →₀ R))
    (hφ : ∀ i j a, φ (Finsupp.single i a) j ≠ 0 → degκ j = degι i) (hcommφ : dκ ∘ₗ φ = φ ∘ₗ dι)
    (hψ : ∀ i j a, ψ (Finsupp.single i a) j ≠ 0 → degν j = degκ i) (hcommψ : dν ∘ₗ ψ = ψ ∘ₗ dκ)
    (hψφ : ∀ i j a, (ψ ∘ₗ φ) (Finsupp.single i a) j ≠ 0 → degν j = degι i)
    (hcomm : dν ∘ₗ (ψ ∘ₗ φ) = (ψ ∘ₗ φ) ∘ₗ dι) :
    finsuppChainComplexHom hdι hdι' hdν hdν' (ψ ∘ₗ φ) hψφ hcomm =
      finsuppChainComplexHom hdι hdι' hdκ hdκ' φ hφ hcommφ ≫
        finsuppChainComplexHom hdκ hdκ' hdν hdν' ψ hψ hcommψ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ congrArg ModuleCat.ofHom <|
    finsuppComponent_comp φ ψ n fun i j a hi h ↦ (hφ i j a h).trans hi

/-- The **chain homotopy induced** by a linear map `h` raising the degree by one: between chain
maps `F` and `G` whose components are those of `φ` and `ψ`, when `φ = d h + h d + ψ`. -/
noncomputable def finsuppChainComplexHomotopy
    {F G : finsuppChainComplex dι degι hdι hdι' ⟶ finsuppChainComplex dκ degκ hdκ hdκ'}
    {φ ψ : (ι →₀ R) →ₗ[R] (κ →₀ R)}
    (hF : ∀ n, F.f n = ModuleCat.ofHom (finsuppComponent degι degκ φ n n))
    (hG : ∀ n, G.f n = ModuleCat.ofHom (finsuppComponent degι degκ ψ n n))
    (h : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hh : ∀ i j a, h (Finsupp.single i a) j ≠ 0 → degκ j = degι i + 1)
    (heq : φ = dκ ∘ₗ h + h ∘ₗ dι + ψ) : Homotopy F G where
  hom i j := ModuleCat.ofHom (finsuppComponent degι degκ h i j)
  zero i j hij := by
    have hzero : finsuppComponent degι degκ h i j = 0 :=
      finsuppComponent_eq_zero h fun i' j' a hi' hne hj' ↦ hij <| by
        rw [ComplexShape.down_Rel, ← hi', ← hj', hh i' j' a hne]
    exact (congrArg ModuleCat.ofHom hzero).trans ModuleCat.ofHom_zero
  comm i := by
    -- `h` raises the degree to `prev i = i + 1`, and `d` lowers it to `next i`.
    have hprev : ∀ i' j' a, degι i' = i → h (Finsupp.single i' a) j' ≠ 0 →
        degκ j' = (ComplexShape.down A).prev i := fun i' j' a hi' hne ↦ by
      rw [ChainComplex.prev, hh i' j' a hne, hi']
    have hnext : ∀ i' j' a, degι i' = i → dι (Finsupp.single i' a) j' ≠ 0 →
        degι j' = (ComplexShape.down A).next i := fun i' j' a hi' hne ↦
      ((ComplexShape.down A).next_eq' (hi' ▸ (hdι i' j' a hne).symm)).symm
    have key : finsuppComponent degι degκ φ i i =
        finsuppComponent degι degκ h ((ComplexShape.down A).next i) i ∘ₗ
            finsuppComponent degι degι dι i ((ComplexShape.down A).next i) +
          finsuppComponent degκ degκ dκ ((ComplexShape.down A).prev i) i ∘ₗ
            finsuppComponent degι degκ h i ((ComplexShape.down A).prev i) +
          finsuppComponent degι degκ ψ i i := by
      rw [← finsuppComponent_comp dι h i hnext, ← finsuppComponent_comp h dκ i hprev,
        ← finsuppComponent_add, ← finsuppComponent_add, heq, add_comm (h ∘ₗ dι)]
    rw [hF, hG]
    exact congrArg ModuleCat.ofHom key

/-- The components of the chain homotopy induced by `h` are the components of `h`. -/
@[simp]
theorem finsuppChainComplexHomotopy_hom
    {F G : finsuppChainComplex dι degι hdι hdι' ⟶ finsuppChainComplex dκ degκ hdκ hdκ'}
    {φ ψ : (ι →₀ R) →ₗ[R] (κ →₀ R)}
    (hF : ∀ n, F.f n = ModuleCat.ofHom (finsuppComponent degι degκ φ n n))
    (hG : ∀ n, G.f n = ModuleCat.ofHom (finsuppComponent degι degκ ψ n n))
    (h : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hh : ∀ i j a, h (Finsupp.single i a) j ≠ 0 → degκ j = degι i + 1)
    (heq : φ = dκ ∘ₗ h + h ∘ₗ dι + ψ) (i j : A) :
    (finsuppChainComplexHomotopy hF hG h hh heq).hom i j =
      ModuleCat.ofHom (finsuppComponent degι degκ h i j) :=
  (rfl)

end ChainComplex

end LinearMap
