/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

/-!
# Invariant maps kill named data whose support is not orthogonal to the invariance

Let `E` be a CM field with Weil data `W`, let `𝒮(V)` be the space of data of signs `s` on `n`,
with Heisenberg operators `ϱ(z)` for `z ∈ 𝔸^n` (read in `E_∞^n × 𝔸_f^n` through
`adelicVectorEquiv`), and let `Ψ·f` be the vector named by a Schwartz–Bruhat function `Ψ` above a
set `S` of finite places disjoint from its conjugate (`TauCeti.WeilData.schrodingerOp`).

Let `I` be an `𝔸`-submodule of `𝔸^n` and `A` a linear map on `𝒮(V)` with `A (ϱ(z) f) = A f` for
`z ∈ I`. If every `y` with `Ψ(y) ≠ 0` has some `z ∈ I` whose finite part satisfies `z_f* y ≠ 0`,
then `A (Ψ·f) = 0`. Indeed, on a small coset of a box the function `Ψ` is a multiple of an
indicator, and a Heisenberg operator of `I` at the places conjugate to `S` multiplies the vector
named by that indicator by a constant `μ ≠ 1`, while `A` is invariant under it.

For matrices, `n` is replaced by `m × n`, and `I` by the maps `z ↦ X z M` with `X` an adelic
`m × p` matrix and `M` an adelic `q × n` matrix: the support condition becomes
`X_f* y M_f* ≠ 0`, for `y` read as an `m × n` matrix.

## Main results

* `TauCeti.WeilData.exists_selfDualAddChar_mul_ne_one`: a nonzero finite adele `x` has a multiple
  `c x` with `ψ₀(c x) ≠ 1`.
* `TauCeti.WeilData.map_schrodingerOp_eq_zero_of_support_not_orthogonal`: `A (Ψ·f) = 0` under the
  support condition above.
* `TauCeti.WeilData.map_schrodingerOp_eq_zero_of_mul_mul_invariant`: the version for the maps
  `z ↦ X z M` on matrices.

## Attribution

Ported from `New.Space.map_eq_zero_of_support_not_orthogonal`, `New.shiftMatrix` and
`New.map_schrodingerOp_eq_zero_of_invariant` in `src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the matrix version is stated on the
space of `Hom(S, T)` for the maps `z ↦ X z Yᴴ ε` with `ε` the standard form of `S`; here it is
stated on the space of data of any signs on `m × n` for the maps `z ↦ X z M`, which gives that
statement for `M = Yᴴ ε`, whose finite part is `Y_f*`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- **`ψ₀` separates the finite adeles.** A nonzero finite adele `x` has a multiple `c x` with
`ψ₀(c x) ≠ 1`. -/
theorem exists_selfDualAddChar_mul_ne_one {x : 𝔸ᶠ[E]} (hx : x ≠ 0) :
    ∃ c : 𝔸ᶠ[E], W.selfDualAddChar (c * x) ≠ 1 := by
  by_contra! h
  refine hx <| eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun ξ ↦
    (W.forall_selfDualAddChar_mul_eq_one_iff _).1 fun u _ ↦ ?_
  rw [mul_comm, ← mul_assoc]
  exact h _

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- Let `S` be disjoint from its conjugate, `A` a linear map on the space of data, and `v` a
finite adelic vector such that `A` is invariant under `ϱ(finVec(conj e_S v))`. If the character
`x ↦ ψ₀(v* (e_S x))` takes a constant value `μ ≠ 1` on the support of a function `Θ` that is
Schwartz–Bruhat above `S`, then `A (Θ·f) = 0`. -/
theorem map_schrodingerOp_eq_zero_of_selfDualAddChar_eq
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Θ : (n → 𝔸ᶠ[E]) → ℂ} (hΘ : IsSchwartzBruhatAbove S Θ) {A : W.spaceOfData s →ₗ[ℂ] F}
    {v : n → 𝔸ᶠ[E]}
    (hA : ∀ f, A (W.dataHeisenbergRep s (W.finVec (star (indicatorOne (K := E) S) • v)) f) = A f)
    {μ : ℂ} (hμ : μ ≠ 1)
    (hΘμ : ∀ x, Θ x ≠ 0 → (W.selfDualAddChar (star v ⬝ᵥ (indicatorOne (K := E) S • x)) : ℂ) = μ)
    (f : W.spaceOfData s) :
    A (W.schrodingerOp s hc ⟨Θ, W.mem_range_schrodingerCombination hc hΘ⟩ f) = 0 := by
  set e := indicatorOne (K := E) S
  -- The vector `conj e · v` lies above `conj S`, so it is its own part above `S ∪ conj S`.
  have hproj : projectPlaces (S ∪ conjPlace ⁻¹' S) (star e • v) = star e • v := by
    rw [projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc, smul_smul, add_mul, hc,
      zero_add, ← star_mul, (isIdempotentElem_indicatorOne S).eq]
  -- That operator multiplies `Θ` by the character, which is `μ` on the support of `Θ`.
  have hρ : W.schrodingerAct e (star e • v) Θ = μ • Θ := by
    rw [W.schrodingerAct_star_smul hc hΘ.project_eq]
    funext x
    by_cases hx : Θ x = 0
    · simp [hx]
    · rw [Pi.smul_apply, smul_eq_mul, ← hΘμ x hx]
  set Θf := W.schrodingerOp s hc ⟨Θ, W.mem_range_schrodingerCombination hc hΘ⟩ f
  have h := W.dataHeisenbergRep_schrodingerOp hc hΘ (star e • v) f
  simp only [hproj] at h
  rw [show (⟨_, _⟩ : LinearMap.range (W.schrodingerCombination S)) =
      μ • ⟨Θ, W.mem_range_schrodingerCombination hc hΘ⟩ from Subtype.ext hρ, map_smul,
    FunLike.coe_smul, Pi.smul_apply] at h
  have hμA : μ • A Θf = A Θf := by rw [← map_smul, ← h, hA]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hμ)).1 (by rw [sub_smul, hμA, one_smul, sub_self])

/-- **Invariant maps kill named data whose support is not orthogonal to the invariance.** Let `S`
be disjoint from its conjugate, `Ψ` Schwartz–Bruhat above `S`, `I` an `𝔸`-submodule of `𝔸^n`, and
`A` a linear map on the space of data with `A (ϱ(z) f) = A f` for `z ∈ I`. If every `y` with
`Ψ(y) ≠ 0` has some `z ∈ I` with `z_f* y ≠ 0`, then `A (Ψ·f) = 0`. -/
theorem map_schrodingerOp_eq_zero_of_support_not_orthogonal
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (I : Submodule 𝔸[E] (n → 𝔸[E]))
    {A : W.spaceOfData s →ₗ[ℂ] F}
    (hA : ∀ z ∈ I, ∀ f, A (W.dataHeisenbergRep s ((adelicVectorEquiv (𝓞 E) E n).symm z) f) = A f)
    (h_supp : ∀ y, Ψ y ≠ 0 → ∃ z ∈ I, star (fun k ↦ (z k).2) ⬝ᵥ y ≠ 0)
    (f : W.spaceOfData s) :
    A (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) = 0 := by
  classical
  -- The functions naming vectors that `A` kills form a subspace; it contains the indicators of
  -- small cosets of boxes near each point of the support of `Ψ`.
  let L : LinearMap.range (W.schrodingerCombination (n := n) S) →ₗ[ℂ] F :=
    A ∘ₗ (ContinuousLinearMap.apply ℂ (W.spaceOfData s) f : _ →ₗ[ℂ] _) ∘ₗ W.schrodingerOp s hc
  suffices hP : Ψ ∈ (LinearMap.ker L).map (LinearMap.range _).subtype by
    obtain ⟨Ψ', hΨ', hΨΨ'⟩ := hP
    rw [show (⟨Ψ, _⟩ : LinearMap.range (W.schrodingerCombination S)) = Ψ' from
      Subtype.ext hΨΨ'.symm]
    exact hΨ'
  refine hΨ.mem_of_indicator_scaledIntegralBox_sub_mem _ fun y hy ↦ ?_
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  obtain ⟨z, hz, hne⟩ := h_supp _ (by rwa [hΨ.project_eq])
  obtain ⟨c, hcne⟩ := W.exists_selfDualAddChar_mul_ne_one hne
  -- A multiple `v` of `z_f` on which `ψ₀(v* ·)` is not `1` at the point of the support.
  set v : n → 𝔸ᶠ[E] := star c • fun k ↦ (z k).2
  have hv (x : n → 𝔸ᶠ[E]) : star v ⬝ᵥ x = c * (star (fun k ↦ (z k).2) ⬝ᵥ x) := by
    rw [star_smul, star_star, smul_dotProduct, smul_eq_mul]
  have hloc : IsLocallyConstant fun x : n → 𝔸ᶠ[E] ↦ W.selfDualAddChar (star v ⬝ᵥ x) := by
    simp only [selfDualAddChar_apply]
    exact isLocallyConstant_finiteAdeleAddChar.comp_continuous (by fun_prop)
  refine ⟨_, hloc.eventually_eq (projectPlaces S y₀), fun t w _ hU ↦ ?_⟩
  have hΘ := (isSchwartzBruhatAbove_scaledIntegralBox (K := E) (ι := n) S t).comp_add (-w)
  simp only [← sub_eq_add_neg] at hΘ
  refine ⟨⟨_, W.mem_range_schrodingerCombination hc hΘ⟩, ?_, rfl⟩
  refine W.map_schrodingerOp_eq_zero_of_selfDualAddChar_eq hc hΘ (v := v) (fun f' ↦ ?_)
    (μ := W.selfDualAddChar (star v ⬝ᵥ projectPlaces S y₀))
    (by rw [hv, Ne, ← Circle.coe_one, Circle.coe_inj]; exact hcne)
    (fun x hx ↦ ?_) f
  · -- The operator is that of a multiple of `z`, under which `A` is invariant.
    let a : 𝔸[E] := (0, W.α * star (indicatorOne (K := E) S) * star c)
    have hvec : W.finVec (star (indicatorOne (K := E) S) • v) =
        (adelicVectorEquiv (𝓞 E) E n).symm (a • z) := by
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · simp [finVec_apply, a]
      · simp [finVec_apply, a, v, Units.smul_def, mul_assoc]
    rw [hvec, hA _ (I.smul_mem a hz)]
  · rw [← projectPlaces_eq_smul]
    exact congrArg ((↑) : Circle → ℂ) (hU x (Set.mem_of_indicator_ne_zero hx))

/-- **The support condition for maps `z ↦ X z M` on matrices.** Let `S` be disjoint from its
conjugate, `Ψ` Schwartz–Bruhat above `S` on `m × n` matrices, `X` an adelic `m × p` matrix and `M`
an adelic `q × n` matrix, and `ℓ` a linear map on the space of data of signs `σ` on `m × n` with
`ℓ (ϱ(X z M) f) = ℓ f` for every adelic `p × q` matrix `z`. If `X_f* y M_f* ≠ 0` for every `y`
with `Ψ(y) ≠ 0`, then `ℓ (Ψ·f) = 0`. -/
theorem map_schrodingerOp_eq_zero_of_mul_mul_invariant {m p q : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q] {σ : m × n → ℤˣ}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (m × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (X : Matrix m p 𝔸[E])
    (M : Matrix q n 𝔸[E]) {ℓ : W.spaceOfData σ →ₗ[ℂ] F}
    (hℓ : ∀ (z : Matrix p q 𝔸[E]) f, ℓ (W.dataHeisenbergRep σ
      ((adelicVectorEquiv (𝓞 E) E (m × n)).symm fun x ↦ (X * z * M) x.1 x.2) f) = ℓ f)
    (h_supp : ∀ y, Ψ y ≠ 0 → (X.map Prod.snd)ᴴ * of (Function.curry y) * (M.map Prod.snd)ᴴ ≠ 0)
    (f : W.spaceOfData σ) :
    ℓ (W.schrodingerOp σ hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) = 0 := by
  classical
  -- The maps `z ↦ X z M` form an `𝔸`-submodule of the vectors on `m × n`.
  let T : Matrix p q 𝔸[E] →ₗ[𝔸[E]] (m × n → 𝔸[E]) :=
    { toFun z x := (X * z * M) x.1 x.2
      map_add' z z' := by
        funext x
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' a z := by
        funext x
        simp [Matrix.mul_smul, Matrix.smul_mul] }
  refine W.map_schrodingerOp_eq_zero_of_support_not_orthogonal hc hΨ (LinearMap.range T)
    (by rintro _ ⟨z, rfl⟩; exact hℓ z) (fun y hy ↦ ?_) f
  obtain ⟨i, j, hij⟩ : ∃ i j, ((X.map Prod.snd)ᴴ * of (Function.curry y) *
      (M.map Prod.snd)ᴴ) i j ≠ 0 := by
    by_contra! h
    exact h_supp y hy (Matrix.ext h)
  -- The entry `(i, j)` of `X_f* y M_f*` is the pairing of `y` with the image of `E_{ij}`.
  refine ⟨T (single i j (1 : 𝔸[E])), LinearMap.mem_range_self T _, ?_⟩
  have he (a : m) (b : n) : (X * single i j (1 : 𝔸[E]) * M) a b = X a i * M j b := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  convert hij using 1
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, he]
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Pi.star_apply,
    conjTranspose_apply, map_apply, of_apply, Function.curry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  -- `𝔸 = E_∞ × 𝔸_f` is a product ring: the finite part of a product is the product of the
  -- finite parts.
  rw [show (X a i * M j b).2 = (X a i).2 * (M j b).2 from rfl, star_mul']
  ring

end TauCeti.WeilData
