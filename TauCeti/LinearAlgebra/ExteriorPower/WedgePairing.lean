/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
-- The exterior algebra basis is used in the proofs of the signs for disjoint products.
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Evaluation formulas for wedge products and pairings

Inside the exterior algebra, the wedge product of exterior powers is the algebra product, and the
wedge product of pure exterior products concatenates their vector families. Pairing
`g₀ ∧ ⋯ ∧ gₙ` with `θ ∧ v` expands along the last vector `v` (`pairingDual_ιMulti_wedge`). Pairing
`x ∧ y` with functionals of which the last ones vanish on the first factor is a product of pairings
(`pairingDual_ιMulti_append_wedge_map`). A
trivialisation in a specified top degree gives the wedge pairing by composing the wedge product
with that trivialisation; the degree transports disappear after identifying the degree with the
finrank, and a wedge pairing is the trivialisation of the exterior-algebra product of its arguments.
In particular, rescaling the trivialisation by `α` rescales the wedge pairing by `α`, and
exchanging the two arguments multiplies it by the sign `(-1) ^ (k * l)`.
A wedge pairing vanishes on a pair whose wedge product vanishes. The wedge product of the images
of `⋀ᵏ M` and `⋀ˡ M` under a linear map vanishes when `⋀ᵏ⁺ˡ M` does
(`exteriorPower.wedge_map_map_eq_zero`). For a free module the wedge pairing is injective in its
first argument (`exteriorPower.wedgePairing_injective`), so summands whose cross wedge products
vanish are annihilators of each other (`exteriorPower.mem_iff_forall_wedgePairing_of_codisjoint`).
On the exterior-power bases induced by a basis `b`, Mathlib's
`exteriorPower.wedgePairing_basis_exteriorPower` evaluates the wedge pairing of `e_s` and `e_t`.
For the basis-induced trivialisation `b.exteriorPowerFinrankEquiv`, the volume of `b.topVector` is
`1`, so `e_s` and `e_t` pair to the shuffle sign of `s` when `s` and `t` are disjoint and zero
otherwise (`exteriorPower.wedgePairing_exteriorPowerFinrankEquiv_apply`). For a basis indexed by
`Fin n`, two pure exterior products pair to the determinant of the concatenation of their families
(`Module.Basis.wedgePairing_exteriorPowerFinrankEquiv_ιMulti`).
The top exterior product `Module.Basis.topVector` of a basis indexed by `Fin n` is the wedge of
the basis vectors; changing the basis multiplies it by the determinant of the new basis in the old
one (`Module.Basis.topVector_eq_det_smul_topVector`), and extending scalars sends it to the top
exterior product of the base-changed basis (`Module.Basis.baseChangeEquiv_tmul_topVector`). The
shuffle signs of a set of `k` indices and of its complement of `l` indices multiply to
`(-1) ^ (k * l)`. Composing a complementary-degree wedge pairing, trivialised by a linear map on
the top exterior power, with the exterior powers of an endomorphism scales it by the determinant
of that endomorphism.
-/

public section

open scoped TensorProduct

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k l : ℕ}

/-- Inside the exterior algebra, the wedge product of exterior powers is the algebra product. -/
@[simp]
theorem coe_wedge (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    (wedge R M k l x y : ExteriorAlgebra R M) = x * y :=
  rfl

/-- The wedge product of pure exterior products concatenates their vector families. -/
@[simp 1100]
theorem wedge_ιMulti (u : Fin k → M) (v : Fin l → M) :
    wedge R M k l (ιMulti R k u) (ιMulti R l v) = ιMulti R (k + l) (Fin.append u v) := by
  apply Subtype.ext
  simp only [coe_wedge, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- The wedge product of two vectors, viewed in degree one, is their exterior product. -/
@[simp 1100]
theorem wedge_oneEquiv_symm_oneEquiv_symm (x y : M) :
    wedge R M 1 1 ((oneEquiv R M).symm x) ((oneEquiv R M).symm y) = ιMulti R 2 ![x, y] := by
  rw [oneEquiv_symm_apply, oneEquiv_symm_apply, wedge_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The wedge of two disjoint exterior basis vectors is the basis vector of their union after
multiplying the first vector by the shuffle sign. The result is viewed in the exterior algebra to
allow any degree indexing the union. -/
theorem coe_wedge_signed_basis_of_disjoint {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι R M) {n : ℕ} (I : Set.powersetCard ι n)
    (K : Set.powersetCard ι k) (J : Set.powersetCard ι l) (hdisj : Disjoint K.val J.val)
    (hunion : K.val ∪ J.val = I.val) :
    (wedge R M k l (((Set.powersetCard.permOfDisjoint hdisj).sign : ℤ) • b.exteriorPower k K)
      (b.exteriorPower l J) : ExteriorAlgebra R M) =
      (b.exteriorPower n I : ExteriorAlgebra R M) := by
  let ε := (Set.powersetCard.permOfDisjoint hdisj).sign
  have hmul : (b.ExteriorAlgebra K.val : ExteriorAlgebra R M) * b.ExteriorAlgebra J.val =
      (ε : ℤ) • b.ExteriorAlgebra I.val := by
    have h := ExteriorAlgebra.basis_mul_of_disjoint b K J hdisj
    rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union, hunion] at h
    simpa [ε, Units.smul_def] using h
  rw [coe_wedge, Submodule.coe_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis b K,
    ← ExteriorAlgebra.basis_eq_coe_basis b J, ← ExteriorAlgebra.basis_eq_coe_basis b I,
    smul_mul_assoc, hmul, smul_smul, Int.units_coe_mul_self ε, one_smul]

/-- **Laplace expansion along the last vector**: the pairing of `g₀ ∧ ⋯ ∧ gₙ` with `θ ∧ v` is
`∑ⱼ (-1) ^ (n + j) gⱼ(v) ⟨g₀ ∧ ⋯ ∧ ĝⱼ ∧ ⋯ ∧ gₙ, θ⟩`. -/
theorem pairingDual_ιMulti_wedge {n : ℕ} (g : Fin (n + 1) → Module.Dual R M) (θ : ⋀[R]^n M)
    (v : M) :
    pairingDual R M (n + 1) (ιMulti R (n + 1) g) (wedge R M n 1 θ ((oneEquiv R M).symm v)) =
      ∑ j : Fin (n + 1), (-1) ^ (n + j : ℕ) * g j v *
        pairingDual R M n (ιMulti R n (g ∘ j.succAbove)) θ := by
  have hθ : θ ∈ Submodule.span R (Set.range (ιMulti R n)) := by
    rw [ιMulti_span]
    trivial
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [oneEquiv_symm_apply, wedge_ιMulti, Fin.append_right_eq_snoc, pairingDual_ιMulti_ιMulti,
      Matrix.det_succ_row _ (Fin.last n)]
    simp [Fin.succAbove_last, Matrix.submatrix, Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy]
    simp [mul_add, Finset.sum_add_distrib]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The wedge product commutes with applying a linear map to both factors. -/
theorem wedge_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (wedge R N k l).compl₁₂ (exteriorPower.map k f) (exteriorPower.map l f) =
      (wedge R M k l).compr₂ (exteriorPower.map (k + l) f) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, coe_wedge,
    exteriorPower.coe_map, map_mul]

/-- Pointwise form of `wedge_map` for rewriting evaluations of wedge products. -/
theorem wedge_map_apply {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedge R N k l (exteriorPower.map k f x) (exteriorPower.map l f y) =
      exteriorPower.map (k + l) f (wedge R M k l x y) :=
  LinearMap.congr_fun₂ (wedge_map f) x y

/-- **The pairing of a wedge product with adapted functionals.** Let `f : N → M` be linear, and let
the functionals `ψ j` on `M` vanish on the image of `f`. For `x` in the image of `⋀ᵏ N` and any `y`,
the pairing of `x ∧ y` with `φ₁ ∧ ⋯ ∧ φₖ ∧ ψ₁ ∧ ⋯ ∧ ψₗ` is the product of the pairings of `x` with
`φ₁ ∧ ⋯ ∧ φₖ` and of `y` with `ψ₁ ∧ ⋯ ∧ ψₗ`. -/
theorem pairingDual_ιMulti_append_wedge_map {N : Type*} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (φ : Fin k → Module.Dual R M) (ψ : Fin l → Module.Dual R M)
    (h : ∀ j, ψ j ∘ₗ f = 0) (x : ⋀[R]^k N) (y : ⋀[R]^l M) :
    pairingDual R M (k + l) (ιMulti R (k + l) (Fin.append φ ψ)) (wedge R M k l (map k f x) y) =
      pairingDual R M k (ιMulti R k φ) (map k f x) * pairingDual R M l (ιMulti R l ψ) y := by
  -- Both sides are bilinear in `x` and `y`, so these may be wedge products of vectors.
  let L : ⋀[R]^k N →ₗ[R] ⋀[R]^l M →ₗ[R] R :=
    ((wedge R M k l).compr₂ (pairingDual R M (k + l) (ιMulti R (k + l) (Fin.append φ ψ)))) ∘ₗ
      map k f
  let L' : ⋀[R]^k N →ₗ[R] ⋀[R]^l M →ₗ[R] R :=
    (LinearMap.mul R R).compl₁₂ (pairingDual R M k (ιMulti R k φ) ∘ₗ map k f)
      (pairingDual R M l (ιMulti R l ψ))
  suffices L = L' from LinearMap.congr_fun₂ this x y
  refine linearMap_ext (AlternatingMap.ext fun u ↦ linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  have h0 (i : Fin k) (j : Fin l) : ψ j (f (u i)) = 0 := LinearMap.congr_fun (h j) (u i)
  -- The matrix of the values of the functionals is block triangular.
  have hM : (Matrix.of fun i j ↦ Fin.append φ ψ j (Fin.append (f ∘ u) v i)).reindex
      finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks (Matrix.of fun i j ↦ φ j (f (u i))) 0
          (Matrix.of fun i j ↦ φ j (v i)) (Matrix.of fun i j ↦ ψ j (v i)) := by
    ext (i | i) (j | j) <;> simp [h0]
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂] at hd
  simpa [L, L', pairingDual_ιMulti_ιMulti, Function.comp_def] using hd

/-- If `⋀ᵏ⁺ˡ M` vanishes, the wedge product of the images of `⋀ᵏ M` and `⋀ˡ M` under a linear map
vanishes. -/
theorem wedge_map_map_eq_zero {N : Type*} [AddCommGroup N] [Module R N]
    [Subsingleton (⋀[R]^(k + l) M)] (f : M →ₗ[R] N) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedge R N k l (exteriorPower.map k f x) (exteriorPower.map l f y) = 0 := by
  rw [wedge_map_apply, Subsingleton.elim (wedge R M k l x y) 0, map_zero]

/-- The wedge pairing vanishes on a pair whose wedge product vanishes. -/
theorem wedgePairing_eq_zero_of_wedge_eq_zero (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) {x : ⋀[R]^k M} {y : ⋀[R]^l M}
    (h : wedge R M k l x y = 0) : wedgePairing vol hkl x y = 0 := by
  rw [LinearMap.compr₂_apply, h, map_zero]

/-- A wedge pairing transported from a specified top degree is the wedge product followed by
the trivialisation in that degree. -/
theorem wedgePairing_eq_compr₂_of_finrank_eq (n : ℕ) (hfin : Module.finrank R M = n)
    (hdeg : k + l = n) (vol : (⋀[R]^n M) ≃ₗ[R] R) :
    wedgePairing
        ((LinearEquiv.ofEq (⋀[R]^(Module.finrank R M) M) (⋀[R]^n M)
          (congrArg (fun d ↦ ⋀[R]^d M) hfin)).trans vol) (hdeg.trans hfin.symm) =
      (wedge R M k l).compr₂ (hdeg ▸ vol) := by
  subst n
  rfl

/-- The wedge pairing of `x` and `y` is `vol` of their product in the exterior algebra, read as an
element `z` of the top exterior power. This removes the degree transport `k + l = finrank R M`
built into `exteriorPower.wedgePairing`, so pairings with different splittings of the top degree
can be compared through the exterior algebra. -/
theorem wedgePairing_apply_eq_of_coe_mul_eq (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (x : ⋀[R]^k M) (y : ⋀[R]^l M)
    (z : ⋀[R]^(Module.finrank R M) M) (h : (x : ExteriorAlgebra R M) * y = z) :
    wedgePairing vol hkl x y = vol z := by
  -- Evaluating a degree-transported functional only depends on the exterior-algebra element.
  have key : ∀ {d e : ℕ} (hde : e = d) (f : ⋀[R]^e M →ₗ[R] R) (w : ⋀[R]^d M) (w' : ⋀[R]^e M),
      (w : ExteriorAlgebra R M) = w' →
        (Eq.rec (motive := fun d _ ↦ ⋀[R]^d M →ₗ[R] R) f hde) w = f w' := by
    rintro d e rfl f w w' hw
    exact congrArg f (Subtype.ext hw)
  exact key _ _ _ _ (by simpa using h)

/-- In complementary degrees `k + l = finrank R M`, the exterior-algebra product of `x` and `y`
lies in the top exterior power. -/
private theorem coe_mul_mem_finrank (hkl : k + l = Module.finrank R M) (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) : (x : ExteriorAlgebra R M) * y ∈ ⋀[R]^(Module.finrank R M) M := by
  rw [← hkl]
  exact SetLike.mul_mem_graded x.property y.property

/-- **The wedge pairing is injective in its first argument**: for a free module `M` and
complementary degrees `k + l = finrank R M`, an element of `⋀ᵏ M` is determined by its wedge
pairings with `⋀ˡ M`. Unlike `exteriorPower.instIsPerfPairWedgePairing`, this does not need `M` to
be finite. -/
theorem wedgePairing_injective [Module.Free R M] (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) : Function.Injective (wedgePairing vol hkl) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (⋀[R]^k M)
    exact Function.injective_of_subsingleton _
  by_cases hfin : Module.Finite R M
  · exact LinearMap.IsPerfPair.bijective_left _ |>.injective
  -- If `M` is not finite then `finrank R M = 0`, so `k = l = 0`, and pairing with `1 ∈ ⋀⁰ M`
  -- is `vol`.
  obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by
    have := Module.finrank_of_not_finite hfin
    omega
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h := LinearMap.congr_fun hx ⟨1, SetLike.GradedOne.one_mem⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hkl x _ ⟨_, coe_mul_mem_finrank hkl x _⟩ rfl,
    LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff, Subtype.ext_iff] at h
  exact Subtype.ext (by simpa using h)

/-- For a free module and complementary degrees `k + l = finrank R M`, an element of `⋀ᵏ M` whose
wedge pairing with every element of `⋀ˡ M` vanishes is zero. -/
theorem eq_zero_of_forall_wedgePairing_eq_zero [Module.Free R M]
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (hkl : k + l = Module.finrank R M)
    {x : ⋀[R]^k M} (h : ∀ y, wedgePairing vol hkl x y = 0) : x = 0 :=
  (injective_iff_map_eq_zero _).1 (wedgePairing_injective vol hkl) x (LinearMap.ext h)

/-- **Annihilators for the wedge pairing**: let `M` be free and `k + l = finrank R M`. If `P` and
`P'` together span `⋀ᵏ M`, `Q` and `Q'` together span `⋀ˡ M`, and the wedge products `P ∧ Q` and
`P' ∧ Q'` vanish, then `P` is the annihilator of `Q` for the wedge pairing. For a decomposition
`⋀ᵏ M = P ⊕ P'` with `k = l` and `P ∧ P' = P' ∧ P = 0`, take `Q = P'` and `Q' = P`. -/
theorem mem_iff_forall_wedgePairing_of_codisjoint [Module.Free R M]
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (hkl : k + l = Module.finrank R M)
    {P P' : Submodule R (⋀[R]^k M)} {Q Q' : Submodule R (⋀[R]^l M)} (hP : Codisjoint P P')
    (hQ : Codisjoint Q Q') (h : ∀ x ∈ P, ∀ y ∈ Q, wedge R M k l x y = 0)
    (h' : ∀ x ∈ P', ∀ y ∈ Q', wedge R M k l x y = 0) {x : ⋀[R]^k M} :
    x ∈ P ↔ ∀ y ∈ Q, wedgePairing vol hkl x y = 0 := by
  refine ⟨fun hx y hy ↦ wedgePairing_eq_zero_of_wedge_eq_zero vol hkl (h x hx y hy), fun hx ↦ ?_⟩
  obtain ⟨c, d, hc, hd, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hP x
  -- The component `d ∈ P'` pairs to zero with `Q'`, and by `hx` also with `Q`.
  suffices d = 0 by rwa [this, add_zero]
  refine eq_zero_of_forall_wedgePairing_eq_zero vol hkl fun y ↦ ?_
  obtain ⟨q, q', hq, hq', rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hQ y
  have hdq := hx q hq
  rw [map_add, LinearMap.add_apply,
    wedgePairing_eq_zero_of_wedge_eq_zero vol hkl (h c hc q hq), zero_add] at hdq
  rw [map_add, hdq, wedgePairing_eq_zero_of_wedge_eq_zero vol hkl (h' d hd q' hq'), zero_add]

/-- Rescaling the trivialisation rescales the wedge pairing: if `vol' = α • vol`, then the wedge
pairing for `vol'` is `α` times the wedge pairing for `vol`. -/
theorem wedgePairing_apply_of_apply_eq_mul {vol vol' : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R}
    (hkl : k + l = Module.finrank R M) {α : R} (h : ∀ z, vol' z = α * vol z)
    (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedgePairing vol' hkl x y = α * wedgePairing vol hkl x y := by
  -- Both pairings are their trivialisation applied to the product `x * y` in the top degree.
  have hz := coe_mul_mem_finrank hkl x y
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol' hkl x y ⟨_, hz⟩ rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol hkl x y ⟨_, hz⟩ rfl, h]

/-- **Graded symmetry of the wedge pairing**: exchanging the two arguments of the wedge pairing
in complementary degrees `k + l` multiplies it by `(-1) ^ (k * l)`. -/
theorem wedgePairing_comm (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (hlk : l + k = Module.finrank R M) (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) :
    wedgePairing vol hlk y x = (-1) ^ (k * l) * wedgePairing vol hkl x y := by
  -- Both pairings are `vol` of a product in the top degree, and `y * x = (-1) ^ (k * l) • (x * y)`.
  have hz := coe_mul_mem_finrank hkl x y
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hkl x y ⟨_, hz⟩ rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol hlk y x ((-1 : R) ^ (k * l) • ⟨_, hz⟩)
      (by rw [SetLike.val_smul, TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
        y.property x.property]),
    map_smul, smul_eq_mul]

/-- For a free module of finrank `n = k + l` and any linear functional `vol` on `⋀^n M`,
precomposing `wedge` followed by `vol` with the exterior powers of an endomorphism `f` scales it
by `det f`. -/
theorem
    wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul [Module.Free R M]
    (hn : Module.finrank R M = n) (hkl : k + l = n) (vol : ⋀[R]^n M →ₗ[R] R)
    (f : M →ₗ[R] M) :
    LinearMap.compl₁₂ ((wedge R M k l).compr₂ (hkl ▸ vol))
      (exteriorPower.map k f) (exteriorPower.map l f) =
      LinearMap.det f • ((wedge R M k l).compr₂ (hkl ▸ vol)) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, LinearMap.compr₂_apply]
  rw [wedge_map_apply]
  subst n
  have htop := LinearMap.map_exteriorPower_finrank_eq_det_smul f
  rw [← hkl] at htop
  rw [htop]
  simp only [LinearMap.smul_apply, map_smul, LinearMap.id_apply, smul_eq_mul]

/-- The top exterior product of a linearly ordered basis is the wedge of its basis vectors
in the order given by the order isomorphism from `Fin (Module.finrank R M)`. -/
theorem _root_.Module.Basis.topVector_eq_ιMulti_orderIso [Nontrivial R] {ι : Type*}
    [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (e : Fin (Module.finrank R M) ≃o ι) :
    b.topVector = exteriorPower.ιMulti R (Module.finrank R M) (b ∘ e) := by
  set s : Set.powersetCard ι (Module.finrank R M) :=
    ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e.toOrderEmbedding := by
    refine OrderEmbedding.eq_of_range_eq ?_
    ext i
    simpa [s] using
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).2 (Finset.mem_univ i)
  rw [← b.topVector_eq_exteriorPower s, exteriorPower.basis_apply, exteriorPower.ιMulti_family, he,
    OrderIso.coe_toOrderEmbedding]

/-- The top exterior product of a basis indexed by `Fin n` is the wedge of the basis vectors in
their given order, read in the degree `finrank R M = n`. -/
theorem _root_.Module.Basis.topVector_eq_ιMulti [Nontrivial R] {n : ℕ}
    (h : Module.finrank R M = n) (b : Module.Basis (Fin n) R M) :
    b.topVector = ιMulti R _ (b ∘ finCongr h) := by
  have he : (Fin.castOrderIso h : Fin _ → Fin n) = finCongr h := by
    funext i
    simp
  rw [b.topVector_eq_ιMulti_orderIso (Fin.castOrderIso h), he]

/-- **Change of basis for the top exterior product**: for two finite linearly ordered bases `b`
and `c`, listed in increasing order by `eb` and `ec`, the top exterior product of `c` is the
determinant of `c` in the basis `b` times the top exterior product of `b`. -/
theorem _root_.Module.Basis.topVector_eq_det_smul_topVector [Nontrivial R] {ι κ : Type*}
    [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R M) (eb : Fin (Module.finrank R M) ≃o ι)
    (ec : Fin (Module.finrank R M) ≃o κ) :
    c.topVector = (b.reindex eb.symm.toEquiv).det (c ∘ ec) • b.topVector := by
  have hb : ⇑(b.reindex eb.symm.toEquiv) = b ∘ eb := funext fun i ↦ by simp
  rw [b.topVector_eq_ιMulti_orderIso eb, c.topVector_eq_ιMulti_orderIso ec, ← hb,
    Module.Basis.exteriorPower_ιMulti_eq_det_smul]

/-- **Base change of the top exterior product**: for a finite linearly ordered basis `b`, the
identification `A ⊗[R] ⋀ⁿ M ≃ ⋀ⁿ (A ⊗[R] M)` of `exteriorPower.baseChangeEquiv` sends
`1 ⊗ b.topVector` to the top exterior product of the base-changed basis `b.baseChange A`, read in
the degree `finrank A (A ⊗[R] M) = n` through `h`. -/
theorem _root_.Module.Basis.baseChangeEquiv_tmul_topVector [Nontrivial R] {ι : Type*}
    [LinearOrder ι] [Fintype ι] (A : Type*) [CommRing A] [Algebra R A] [Nontrivial A]
    (b : Module.Basis ι R M) (h : Module.finrank R M = Module.finrank A (A ⊗[R] M)) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[A]^· (A ⊗[R] M)) h)
        (baseChangeEquiv R M A _ (1 ⊗ₜ[R] b.topVector)) = (b.baseChange A).topVector := by
  set e := Fintype.orderIsoFinOfCardEq ι (Module.finrank_eq_card_basis b).symm
  rw [b.topVector_eq_ιMulti_orderIso e, baseChangeEquiv_tmul_ιMulti, one_smul, ofEq_ιMulti h,
    (b.baseChange A).topVector_eq_ιMulti_orderIso ((Fin.castOrderIso h.symm).trans e)]
  congr 1
  ext i
  simp [Module.Basis.baseChange_apply]

/-- The top vector of a basis indexed by `Fin n` is the ordered product of its vectors
in the exterior algebra. -/
theorem _root_.Module.Basis.coe_topVector_eq_ιMulti [Nontrivial R] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (h : Module.finrank R M = n) :
    (b.topVector : ExteriorAlgebra R M) = ExteriorAlgebra.ιMulti R n b := by
  rw [b.topVector_eq_ιMulti h, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.ιMulti_apply]
  simp only [Function.comp_apply]
  rw [List.ofFn_congr h]
  simp

/-- The top-degree trivialisation induced by a finite linearly ordered basis sends `b.topVector`
to `1`. -/
@[simp]
theorem _root_.Module.Basis.exteriorPowerFinrankEquiv_apply_topVector [Nontrivial R]
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) :
    b.exteriorPowerFinrankEquiv b.topVector = 1 := by
  rw [← b.topVector_eq_exteriorPower ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩,
    basis_apply, b.exteriorPowerFinrankEquiv_apply_ιMulti_family]

/-- The inverse of `b.exteriorPowerFinrankEquiv` sends a scalar to that multiple of
`b.topVector`. -/
@[simp]
theorem _root_.Module.Basis.exteriorPowerFinrankEquiv_symm_apply [Nontrivial R]
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) (r : R) :
    b.exteriorPowerFinrankEquiv.symm r = r • b.topVector := by
  rw [← b.topVector_eq_exteriorPower ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩]
  exact b.exteriorPowerFinrankEquiv_symm_apply_eq_smul _ r

/-- **The wedge pairing for a basis trivialisation on exterior-power basis vectors**:
with `vol = b.exteriorPowerFinrankEquiv`, `e_s` and `e_t` pair to `sign s • 1` when `s` and `t`
are disjoint, and to `0` otherwise. -/
theorem wedgePairing_exteriorPowerFinrankEquiv_apply
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M)
    (hkl : k + l = Module.finrank R M)
    (s : Set.powersetCard ι k) (t : Set.powersetCard ι l) :
    wedgePairing b.exteriorPowerFinrankEquiv hkl (b.exteriorPower k s) (b.exteriorPower l t) =
      if Disjoint s.val t.val then Set.powersetCard.sign s • (1 : R) else 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [wedgePairing_basis_exteriorPower _ hkl b s t,
      b.exteriorPowerFinrankEquiv_apply_topVector, one_smul]
    split_ifs <;> simp

/-- **The wedge pairing for a basis trivialisation on pure exterior products**: for a basis `b`
indexed by `Fin n` and `vol = b.exteriorPowerFinrankEquiv`, the exterior products of `u` and `v`
pair to the determinant of the concatenated family `u, v` against `b`. -/
theorem _root_.Module.Basis.wedgePairing_exteriorPowerFinrankEquiv_ιMulti {n : ℕ}
    (b : Module.Basis (Fin n) R M) (hkl : k + l = Module.finrank R M) (hn : k + l = n)
    (u : Fin k → M) (v : Fin l → M) :
    wedgePairing b.exteriorPowerFinrankEquiv hkl (ιMulti R k u) (ιMulti R l v) =
      b.det (Fin.append u v ∘ Fin.cast hn.symm) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  subst hn
  have h : (ιMulti R (k + l) (Fin.append u v) : ⋀[R]^(k + l) M) =
      b.det (Fin.append u v) • ιMulti R (k + l) b := b.exteriorPower_ιMulti_eq_det_smul _
  rw [wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ (b.det (Fin.append u v) • b.topVector)]
  · simp
  · rw [← coe_wedge, wedge_ιMulti, h, Submodule.coe_smul, Submodule.coe_smul,
      b.coe_topVector_eq_ιMulti hkl.symm, ιMulti_apply_coe]

end exteriorPower

namespace Set.powersetCard

/-- **The shuffle signs of complementary index sets**: for a set `s` of `k` indices whose
complement has `l` indices, `sign s * sign sᶜ = (-1) ^ (k * l)`. The two shuffles differ by moving
the block `sᶜ` past the block `s`. -/
theorem sign_mul_sign_compl {I : Type*} [LinearOrder I] [Fintype I] {k l : ℕ}
    (h : l + k = Fintype.card I) (s : powersetCard I k) :
    powersetCard.sign s * powersetCard.sign (compl h s) = (-1) ^ (k * l) := by
  -- Compare `e_s ∧ e_{sᶜ}` and `e_{sᶜ} ∧ e_s` in the exterior algebra of `I → ℤ`, where they are
  -- `sign s` and `sign sᶜ` times the top basis vector.
  set t := compl h s
  have h' : k + l = Fintype.card I := by omega
  have hst : Disjoint s.val t.val :=
    (disjoint_iff_eq_compl h').2 ((compl h).symm_apply_apply s).symm
  set b := Pi.basisFun ℤ I
  -- Both products of `e_s` and `e_t` are signed copies of the top basis vector `e_univ`.
  have hmul : ∀ {m n : ℕ} (_ : m + n = Fintype.card I) (u : powersetCard I m)
      (v : powersetCard I n) (_ : Disjoint u.val v.val),
      b.ExteriorAlgebra u * b.ExteriorAlgebra v =
        powersetCard.sign u • b.ExteriorAlgebra Finset.univ := fun hmn u v huv ↦ by
    have hunion : (disjUnion huv : Finset I) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by
        rw [coe_disjUnion, Finset.card_disjUnion, mem_iff.1 u.property, mem_iff.1 v.property, hmn]
    rw [ExteriorAlgebra.basis_mul_of_disjoint b u v huv,
      ← sign_eq_permOfDisjoint_sign hmn u v huv, hunion]
  -- Exterior products of degrees `k` and `l` commute up to `(-1) ^ (l * k)`.
  have hcomm : b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      (-1 : ℤˣ) ^ (l * k) • (b.ExteriorAlgebra t * b.ExteriorAlgebra s) := by
    simp only [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.ιMulti_family]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℤ) _ _
  rw [hmul h' s t hst, hmul h t s hst.symm, smul_smul] at hcomm
  -- Comparing the coefficients of `e_univ` gives `sign s = (-1) ^ (l * k) * sign t`.
  have hcoef := congrArg (fun x ↦ b.ExteriorAlgebra.repr x Finset.univ) hcomm
  simp only [Units.smul_def, map_zsmul, smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoef
  rw [Units.ext hcoef, mul_assoc, Int.units_mul_self, mul_one, mul_comm]

end Set.powersetCard
