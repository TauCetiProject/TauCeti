/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.Contraction.Linear.GaussianElimination
import TauCeti.Data.Finsupp.MapDomain

/-!
# Graded free differential modules as chain complexes

Let `d` be a square-zero endomorphism of the free module `ι →₀ R` on a set `ι` of generators,
graded by `deg : ι → ℕ`, which lowers the degree by one: the coefficient `⟨d i, j⟩` vanishes
unless `deg i = deg j + 1`. Then the free modules on the generators of each degree, with the
components of `d` as differentials, form a chain complex of `R`-modules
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
  from the chain map of `φ` to that of `ψ` (`LinearMap.finsuppChainComplexHomotopy`);
* a contraction whose inclusion and projection preserve degrees and whose homotopy raises degrees
  by one is a homotopy equivalence of chain complexes
  (`TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv`).

In particular, Gaussian elimination of a pair of generators `x, y` with `deg x = deg y + 1`, joined
by a unit coefficient, is a homotopy equivalence of chain complexes
(`LinearMap.gaussianEliminationHomotopyEquiv`), so it preserves homology in each degree, and not
only the total homology computed by `TauCeti.LinearContraction.homologyEquiv`. This is the graded
form of the algebraic model of a birth or death of a pair of critical points.

## Main definitions

* `LinearMap.finsuppComponent`: the component of a linear map between free modules from one
  degree to another.
* `LinearMap.finsuppChainComplex`: the chain complex of a graded free differential module.
* `LinearMap.finsuppChainComplexHom`: the chain map induced by a degree-preserving linear map.
* `LinearMap.finsuppChainComplexHomotopy`: the chain homotopy induced by a degree-raising map.
* `TauCeti.LinearContraction.finsuppChainComplexHomotopyEquiv`: the homotopy equivalence of a
  graded contraction.
* `LinearMap.gaussianEliminationHomotopyEquiv`: the homotopy equivalence of Gaussian elimination.

## References

* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
-/

public section

open CategoryTheory Finsupp

universe u v

namespace LinearMap

variable {R : Type u} {ι κ ν : Type v} [Ring R]

/-! ### Components between degrees -/

section Component

variable (degι : ι → ℕ) (degκ : κ → ℕ)

/-- The **component** of a linear map `φ` between free modules from degree `n` to degree `m`: `φ`
applied to the chains on the generators of degree `n`, restricted to the generators of degree
`m`. -/
@[expose]
noncomputable def finsuppComponent (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) (n m : ℕ) :
    ({i // degι i = n} →₀ R) →ₗ[R] ({j // degκ j = m} →₀ R) where
  toFun c := (φ (c.mapDomain Subtype.val)).subtypeDomain fun j ↦ degκ j = m
  map_add' c c' := by simp [mapDomain_add]
  map_smul' a c := by
    rw [mapDomain_smul, map_smul]
    ext j
    simp

variable {degι degκ}

/-- The component of `φ` applied to a chain of degree `n` is `φ` of that chain restricted to the
generators of degree `m`. -/
theorem finsuppComponent_apply_eq_subtypeDomain (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : ℕ}
    (c : {i // degι i = n} →₀ R) :
    finsuppComponent degι degκ φ n m c =
      (φ (c.mapDomain Subtype.val)).subtypeDomain fun j ↦ degκ j = m :=
  rfl

/-- The coefficients of the component of `φ` are coefficients of `φ`. -/
@[simp]
theorem finsuppComponent_apply (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : ℕ}
    (c : {i // degι i = n} →₀ R) (j : {j // degκ j = m}) :
    finsuppComponent degι degκ φ n m c j = φ (c.mapDomain Subtype.val) j :=
  rfl

/-- A coefficient of `φ` applied to a chain on the generators satisfying `p` is nonzero only if
the same coefficient of `φ` applied to one of these generators is. -/
private theorem exists_apply_single_ne_zero (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {p : ι → Prop}
    {c : Subtype p →₀ R} {j : κ} (h : φ (c.mapDomain Subtype.val) j ≠ 0) :
    ∃ (i : Subtype p) (a : R), φ (Finsupp.single (i : ι) a) j ≠ 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp at h
  | add c c' hc hc' =>
    rw [mapDomain_add, map_add, _root_.add_apply] at h
    by_cases h' : φ (c.mapDomain Subtype.val) j = 0
    · exact hc' (by rwa [h', zero_add] at h)
    · exact hc h'
  | single i a => exact ⟨i, a, by rwa [mapDomain_single] at h⟩

/-- If `φ` sends the chains of degree `n` to chains of degree `l`, then its component from degree
`n` to degree `l` loses nothing: pushed forward to all generators, it is `φ` itself. -/
theorem mapDomain_finsuppComponent (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n l : ℕ}
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j = l)
    (c : {i // degι i = n} →₀ R) :
    (finsuppComponent degι degκ φ n l c).mapDomain Subtype.val = φ (c.mapDomain Subtype.val) := by
  rw [finsuppComponent_apply_eq_subtypeDomain]
  refine mapDomain_subtypeDomain_of_support_subset _ _ fun j hj ↦ ?_
  obtain ⟨i, a, hia⟩ := exists_apply_single_ne_zero φ (mem_support_iff.1 hj)
  exact hφ i j a i.property hia

/-- **Components compose.** If `φ` sends the chains of degree `n` to chains of degree `l`, then
the component of `ψ ∘ φ` from degree `n` to degree `m` is the component of `φ` from `n` to `l`
followed by that of `ψ` from `l` to `m`. -/
theorem finsuppComponent_comp {degν : ν → ℕ} (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (ψ : (κ →₀ R) →ₗ[R] (ν →₀ R)) {n l : ℕ} (m : ℕ)
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j = l) :
    finsuppComponent degι degν (ψ ∘ₗ φ) n m =
      finsuppComponent degκ degν ψ l m ∘ₗ finsuppComponent degι degκ φ n l :=
  LinearMap.ext fun c ↦ Finsupp.ext fun j ↦ by
    simp only [LinearMap.comp_apply, finsuppComponent_apply, mapDomain_finsuppComponent φ hφ]

/-- The component of `φ` from degree `n` to degree `m` vanishes when `φ` sends no generator of
degree `n` to a combination involving a generator of degree `m`. -/
theorem finsuppComponent_eq_zero (φ : (ι →₀ R) →ₗ[R] (κ →₀ R)) {n m : ℕ}
    (hφ : ∀ i j a, degι i = n → φ (Finsupp.single i a) j ≠ 0 → degκ j ≠ m) :
    finsuppComponent degι degκ φ n m = 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun j ↦ ?_
  rw [finsuppComponent_apply, LinearMap.zero_apply]
  by_contra h
  obtain ⟨i, a, hia⟩ := exists_apply_single_ne_zero φ h
  exact hφ i j a i.property hia j.property

/-- The component of the identity from a degree to itself is the identity. -/
@[simp]
theorem finsuppComponent_id (n : ℕ) :
    finsuppComponent degι degι (LinearMap.id : (ι →₀ R) →ₗ[R] (ι →₀ R)) n n = LinearMap.id :=
  LinearMap.ext fun c ↦ subtypeDomain_mapDomain_subtype c

@[simp]
theorem finsuppComponent_zero (n m : ℕ) :
    finsuppComponent degι degκ (0 : (ι →₀ R) →ₗ[R] (κ →₀ R)) n m = 0 :=
  LinearMap.ext fun c ↦ Finsupp.ext fun j ↦ by simp

@[simp]
theorem finsuppComponent_add (φ ψ : (ι →₀ R) →ₗ[R] (κ →₀ R)) (n m : ℕ) :
    finsuppComponent degι degκ (φ + ψ) n m =
      finsuppComponent degι degκ φ n m + finsuppComponent degι degκ ψ n m :=
  LinearMap.ext fun c ↦ Finsupp.ext fun j ↦ by simp

end Component

/-! ### The chain complex -/

section ChainComplex

variable {dι : Module.End R (ι →₀ R)} {dκ : Module.End R (κ →₀ R)} {degι : ι → ℕ}
  {degκ : κ → ℕ}

/-- A map lowering the degree by one sends the chains of degree `n + 1` to chains of degree `n`. -/
private theorem eq_of_lowers {i j : ι} {a : R} {n : ℕ}
    (hdeg : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1)
    (hn : degι i = n + 1) (h : dι (Finsupp.single i a) j ≠ 0) : degι j = n := by
  have := hdeg i j a h
  omega

variable (dι degι) in
/-- **The chain complex of a graded free differential module.** If the square-zero endomorphism
`d` of `ι →₀ R` lowers the degree `deg` of the generators by one, its components are the
differentials of a chain complex of `R`-modules indexed by `ℕ`, whose term in degree `n` is the
free module on the generators of degree `n`. -/
-- The body is exposed so that the terms of the complex compute to the free modules on the
-- generators of each degree, which the statements of `finsuppChainComplex_X` and
-- `finsuppChainComplex_d` need.
@[expose]
noncomputable def finsuppChainComplex
    (hdeg : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1)
    (hd : dι ∘ₗ dι = 0) : ChainComplex (ModuleCat R) ℕ where
  X n := ModuleCat.of R ({i // degι i = n} →₀ R)
  d i j := ModuleCat.ofHom (finsuppComponent degι degι dι i j)
  shape i j hij := by
    rw [finsuppComponent_eq_zero, ModuleCat.ofHom_zero]
    intro i' j' a hi' h hj'
    have := hdeg i' j' a h
    exact hij (by simp only [ComplexShape.down_Rel]; omega)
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
theorem finsuppChainComplex_X (n : ℕ) :
    (finsuppChainComplex dι degι hdι hdι').X n = ModuleCat.of R ({i // degι i = n} →₀ R) :=
  (rfl)

/-- The differentials of the chain complex of a graded free differential module are the
components of `d`. -/
theorem finsuppChainComplex_d (i j : ℕ) :
    (finsuppChainComplex dι degι hdι hdι').d i j =
      ModuleCat.ofHom (finsuppComponent degι degι dι i j) :=
  (rfl)

/-- The differential of the chain complex of a graded free differential module from degree `n + 1`
to degree `n`, applied to a chain, is the component of `d` applied to that chain. -/
@[simp]
theorem finsuppChainComplex_d_apply (n : ℕ) (c : {i // degι i = n + 1} →₀ R) :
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
    (n : ℕ) :
    (finsuppChainComplexHom hdι hdι' hdκ hdκ' φ hφ hcomm).f n =
      ModuleCat.ofHom (finsuppComponent degι degκ φ n n) :=
  (rfl)

/-- The chain map induced by `φ` sends a chain of degree `n` to the component of `φ` applied to
that chain. -/
@[simp]
theorem finsuppChainComplexHom_f_apply (φ : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hφ : ∀ i j a, φ (Finsupp.single i a) j ≠ 0 → degκ j = degι i) (hcomm : dκ ∘ₗ φ = φ ∘ₗ dι)
    (n : ℕ) (c : {i // degι i = n} →₀ R) :
    ((finsuppChainComplexHom hdι hdι' hdκ hdκ' φ hφ hcomm).f n).hom c =
      finsuppComponent degι degκ φ n n c :=
  (rfl)

/-- The chain map induced by the identity is the identity. -/
theorem finsuppChainComplexHom_id :
    finsuppChainComplexHom hdι hdι' hdι hdι' LinearMap.id
      (fun _ _ _ h ↦ congrArg degι (Finsupp.single_apply_ne_zero.1 h).1) (by simp) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ congrArg ModuleCat.ofHom (finsuppComponent_id n)

/-- The chain map induced by a composite is the composite of the chain maps. -/
theorem finsuppChainComplexHom_comp {degν : ν → ℕ} {dν : Module.End R (ν →₀ R)}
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
      finsuppComponent_eq_zero h fun i' j' a _ hne _ ↦ hij <| by
        have := hh i' j' a hne
        simp only [ComplexShape.down_Rel]
        omega
    exact (congrArg ModuleCat.ofHom hzero).trans ModuleCat.ofHom_zero
  comm i := by
    -- `h` raises the degree to `prev i = i + 1`, and `d` lowers it to `next i`.
    have hprev : ∀ i' j' a, degι i' = i → h (Finsupp.single i' a) j' ≠ 0 →
        degκ j' = (ComplexShape.down ℕ).prev i := fun i' j' a hi' hne ↦ by
      rw [ChainComplex.prev, hh i' j' a hne, hi']
    have hnext : ∀ i' j' a, degι i' = i → dι (Finsupp.single i' a) j' ≠ 0 →
        degι j' = (ComplexShape.down ℕ).next i := fun i' j' a hi' hne ↦ by
      rw [← hi', hdι i' j' a hne, ChainComplex.next_nat_succ]
    have key : finsuppComponent degι degκ φ i i =
        finsuppComponent degι degκ h ((ComplexShape.down ℕ).next i) i ∘ₗ
            finsuppComponent degι degι dι i ((ComplexShape.down ℕ).next i) +
          finsuppComponent degκ degκ dκ ((ComplexShape.down ℕ).prev i) i ∘ₗ
            finsuppComponent degι degκ h i ((ComplexShape.down ℕ).prev i) +
          finsuppComponent degι degκ ψ i i := by
      rw [← finsuppComponent_comp dι h i hnext, ← finsuppComponent_comp h dκ i hprev,
        ← finsuppComponent_add, ← finsuppComponent_add, heq, add_comm (h ∘ₗ dι)]
    rw [hF, hG]
    exact congrArg ModuleCat.ofHom key

end ChainComplex

end LinearMap

/-! ### Graded contractions -/

namespace TauCeti.LinearContraction

open LinearMap

variable {R : Type u} {ι κ : Type v} [Ring R] {dι : Module.End R (ι →₀ R)}
  {dκ : Module.End R (κ →₀ R)} {degι : ι → ℕ} {degκ : κ → ℕ}
  {hdι : ∀ i j a, dι (Finsupp.single i a) j ≠ 0 → degι i = degι j + 1} {hdι' : dι ∘ₗ dι = 0}
  {hdκ : ∀ i j a, dκ (Finsupp.single i a) j ≠ 0 → degκ i = degκ j + 1} {hdκ' : dκ ∘ₗ dκ = 0}

variable (hdι hdι' hdκ hdκ') in
/-- **A graded contraction is a homotopy equivalence of chain complexes.** If the inclusion and
the projection of a contraction of `(ι →₀ R, dι)` onto `(κ →₀ R, dκ)` preserve the degrees of the
generators and its homotopy raises them by one, then the projection is a homotopy equivalence from
the chain complex of `dι` to that of `dκ`, with homotopy inverse the inclusion. -/
noncomputable def finsuppChainComplexHomotopyEquiv (c : LinearContraction dι dκ)
    (hincl : ∀ i j a, c.incl (Finsupp.single i a) j ≠ 0 → degι j = degκ i)
    (hproj : ∀ i j a, c.proj (Finsupp.single i a) j ≠ 0 → degκ j = degι i)
    (hhomotopy : ∀ i j a, c.homotopy (Finsupp.single i a) j ≠ 0 → degι j = degι i + 1) :
    HomotopyEquiv (finsuppChainComplex dι degι hdι hdι')
      (finsuppChainComplex dκ degκ hdκ hdκ') where
  hom := finsuppChainComplexHom hdι hdι' hdκ hdκ' c.proj hproj c.proj_comp_dM.symm
  inv := finsuppChainComplexHom hdκ hdκ' hdι hdι' c.incl hincl c.dM_comp_incl
  homotopyHomInvId :=
    (finsuppChainComplexHomotopy (φ := LinearMap.id) (ψ := c.incl ∘ₗ c.proj)
      (fun n ↦ congrArg ModuleCat.ofHom (finsuppComponent_id n).symm)
      (fun n ↦ congrArg ModuleCat.ofHom
        (finsuppComponent_comp c.proj c.incl n fun i j a hi h ↦ (hproj i j a h).trans hi).symm)
      c.homotopy hhomotopy
      (by rw [c.dM_comp_homotopy_add_homotopy_comp_dM]; abel)).symm
  homotopyInvHomId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun n ↦
    congrArg ModuleCat.ofHom <|
      (finsuppComponent_comp c.incl c.proj n fun i j a hi h ↦ (hincl i j a h).trans hi).symm.trans
        (by rw [c.proj_comp_incl, finsuppComponent_id]; rfl)

end TauCeti.LinearContraction

/-! ### Gaussian elimination -/

namespace LinearMap

variable {R : Type u} {ι : Type v} [Ring R] {d : Module.End R (ι →₀ R)} {deg : ι → ℕ} {x y : ι}

/-- If `d` lowers the degree of the generators by one and the cancelled pair has
`deg x = deg y + 1`, then the reduced differential of Gaussian elimination also lowers the degree
by one. -/
theorem eq_add_one_of_gaussianElimination_single_apply_ne_zero
    (hdeg : ∀ i j a, d (Finsupp.single i a) j ≠ 0 → deg i = deg j + 1)
    (hxy : deg x = deg y + 1) {i j : ({x, y}ᶜ : Set ι)} {a : R}
    (h : d.gaussianElimination x y (Finsupp.single i a) j ≠ 0) : deg i = deg j + 1 := by
  by_cases hij : d (Finsupp.single i a) j = 0
  · by_cases hy : d (Finsupp.single i a) y = 0
    · exact absurd (gaussianElimination_single_apply_eq_zero hij (.inl hy)) h
    by_cases hj : d (Finsupp.single x 1) j = 0
    · exact absurd (gaussianElimination_single_apply_eq_zero hij (.inr hj)) h
    rw [hdeg _ _ _ hy, ← hxy, hdeg _ _ _ hj]
  · exact hdeg _ _ _ hij

variable (hdeg : ∀ i j a, d (Finsupp.single i a) j ≠ 0 → deg i = deg j + 1) (hd : d ∘ₗ d = 0)
  (hxy : deg x = deg y + 1) (hu : IsUnit (d (Finsupp.single x 1) y))

include hdeg hxy in
private theorem gaussianEliminationContraction_incl_degree {i : ({x, y}ᶜ : Set ι)} {j : ι} {a : R}
    (h : (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).incl
      (Finsupp.single i a) j ≠ 0) : deg j = deg i := by
  rw [gaussianEliminationContraction_incl_apply, mapDomain_single, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul] at h
  by_cases hij : (i : ι) = j
  · rw [hij]
  rw [single_eq_of_ne' hij, zero_sub, neg_ne_zero] at h
  obtain rfl : x = j := by
    by_contra hxj
    rw [single_eq_of_ne' hxj, mul_zero] at h
    exact h rfl
  rw [single_eq_same, mul_one] at h
  rw [hxy, hdeg _ _ _ (left_ne_zero_of_mul h)]

include hdeg hxy in
private theorem gaussianEliminationContraction_proj_degree {i : ι} {j : ({x, y}ᶜ : Set ι)} {a : R}
    (h : (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).proj
      (Finsupp.single i a) j ≠ 0) : deg j = deg i := by
  rw [gaussianEliminationContraction_proj_apply, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, subtypeDomain_apply, subtypeDomain_apply] at h
  by_cases hij : i = j
  · rw [hij]
  rw [single_eq_of_ne' hij, zero_sub, neg_ne_zero] at h
  obtain rfl : i = y := by
    by_contra hiy
    rw [single_eq_of_ne' hiy, zero_mul, zero_mul] at h
    exact h rfl
  have := hdeg _ _ _ (right_ne_zero_of_mul h)
  omega

include hxy in
private theorem gaussianEliminationContraction_homotopy_degree {i j : ι} {a : R}
    (h : (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).homotopy
      (Finsupp.single i a) j ≠ 0) : deg j = deg i + 1 := by
  rw [gaussianEliminationContraction_homotopy, gaussianEliminationHomotopy_apply,
    _root_.smul_apply, smul_eq_mul] at h
  obtain rfl : i = y := by
    by_contra hiy
    rw [single_eq_of_ne' hiy, zero_mul, zero_mul] at h
    exact h rfl
  obtain rfl : x = j := by
    by_contra hxj
    rw [single_eq_of_ne' hxj, mul_zero] at h
    exact h rfl
  exact hxy

/-- **Gaussian elimination is a homotopy equivalence of chain complexes.** If `d` squares to zero
and lowers the degree of the generators by one, and `x, y` are generators with
`deg x = deg y + 1` joined by a unit coefficient `⟨d x, y⟩`, then the chain complex of `d` is
homotopy equivalent to the chain complex of the reduced differential on the remaining generators,
by the projection of Gaussian elimination. In particular their homologies agree in each
degree. -/
noncomputable def gaussianEliminationHomotopyEquiv :
    HomotopyEquiv (finsuppChainComplex d deg hdeg hd)
      (finsuppChainComplex (d.gaussianElimination x y) (fun i ↦ deg i)
        (fun _ _ _ ↦ eq_add_one_of_gaussianElimination_single_apply_ne_zero hdeg hxy)
        (gaussianElimination_comp_self hd (by rintro rfl; omega) hu)) :=
  (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).toLinearContraction
    |>.finsuppChainComplexHomotopyEquiv _ _ _ _
      (fun _ _ _ ↦ gaussianEliminationContraction_incl_degree hdeg hd hxy hu)
      (fun _ _ _ ↦ gaussianEliminationContraction_proj_degree hdeg hd hxy hu)
      (fun _ _ _ ↦ gaussianEliminationContraction_homotopy_degree hd hxy hu)

/-- The homotopy equivalence of Gaussian elimination is the projection of Gaussian elimination in
each degree. -/
@[simp]
theorem gaussianEliminationHomotopyEquiv_hom_f (n : ℕ) :
    (gaussianEliminationHomotopyEquiv hdeg hd hxy hu).hom.f n =
      ModuleCat.ofHom (finsuppComponent deg (fun i : ({x, y}ᶜ : Set ι) ↦ deg i)
        (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).proj n n) :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of Gaussian elimination is the inclusion of
Gaussian elimination in each degree. -/
@[simp]
theorem gaussianEliminationHomotopyEquiv_inv_f (n : ℕ) :
    (gaussianEliminationHomotopyEquiv hdeg hd hxy hu).inv.f n =
      ModuleCat.ofHom (finsuppComponent (fun i : ({x, y}ᶜ : Set ι) ↦ deg i) deg
        (d.gaussianEliminationContraction x y hd (by rintro rfl; omega) hu).incl n n) :=
  (rfl)

end LinearMap
