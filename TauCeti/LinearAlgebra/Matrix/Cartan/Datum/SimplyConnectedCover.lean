/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
public import TauCeti.LinearAlgebra.PerfectPairing.Prod

/-!
# The simply connected cover of a Cartan datum times a torus

Let `D` be a Cartan datum on lattices `(X, Y)` with finitely many simple roots and nonsingular
Cartan matrix `A`, for instance a datum of finite type. The **central coweights** of `D` are the
`y ∈ Y` with `⟨αᵢ, y⟩ = 0` for every `i`; they form a lattice `Z`, the cocharacter lattice of the
connected centre of the corresponding reductive group. This file constructs the datum of the simply
connected cover times a torus: the product of the simply connected datum of `A`, on
`(Hom(ℤ^ι, ℤ), ℤ^ι)`, with the torus `(Hom(Z, ℤ), Z)`. It comes with a morphism to `D`, given on
coweights by `(c, z) ↦ ∑ᵢ cᵢ hᵢ + z` and on weights by `x ↦ ((⟨x, hᵢ⟩)ᵢ, x|_Z)`.

Both maps are injective, and `det A` times any coweight is in the image, so the morphism is a
central isogeny. On weights it embeds `X` in `P ⊕ Z^∨`, where `P = Hom(ℤ^ι, ℤ)` is the weight
lattice of the simply connected semisimple datum and `Z^∨ = Hom(Z, ℤ)`. The restriction `X → Z^∨` is
surjective, and its kernel consists of the weights with a nonzero multiple in the root lattice. So
`Z^∨` is the image of `X` under the projection of `ℚ ⊗ X` along the span of the roots.

No finiteness of `X` or `Y` is needed: `Z` is a direct summand of `Y`, because the values of the
roots embed `Y / Z` in `ℤ^ι`.

## Main definitions

* `TauCeti.CartanDatum.centralCoweights`: the coweights on which every root vanishes.
* `TauCeti.CartanDatum.prodTorus`: the product of a Cartan datum with a torus, a pair of lattices in
  perfect duality without roots. The index type of the simple roots does not change.
* `TauCeti.CartanDatum.simplyConnectedCover`: the simply connected cover times a torus.
* `TauCeti.CartanDatum.simplyConnectedCoverHom`: its morphism to the datum.
* `TauCeti.CartanDatum.glTwo`: the Cartan datum of `GL₂`.

## Main results

* `TauCeti.CartanDatum.simplyConnectedCoverHom_injective` and
  `TauCeti.CartanDatum.weightMap_simplyConnectedCoverHom_injective`: the morphism is injective on
  coweights and on weights.
* `TauCeti.CartanDatum.det_smul_mem_range_simplyConnectedCoverHom`: its cokernel on coweights is
  killed by the determinant of the Cartan matrix.
* `TauCeti.CartanDatum.restrictCentral_eq_zero_iff` and
  `TauCeti.CartanDatum.restrictCentral_surjective`: the kernel and the image of `X → Z^∨`.
* `TauCeti.CartanDatum.exists_smul_mem_span_root_simplyConnectedCover_iff`: `P` is the saturation of
  the root lattice in `P ⊕ Z^∨`.
* `TauCeti.CartanDatum.mem_range_weightMap_simplyConnectedCoverHom_glTwo_iff`: for `GL₂` the image
  of the weights is `{(n, c) : n ≡ c mod 2}`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §2.2.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §19.d and Appendix C.
-/

public section

open Function Module
open scoped Matrix

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-! ### Products with a torus -/

section ProdTorus

variable {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (p : T →ₗ[ℤ] T' →ₗ[ℤ] ℤ) [p.IsPerfPair]

/-- The **product of a Cartan datum with a torus**, that is with a pair of lattices `(T, T')` in
perfect duality: the simple roots and coroots are those of `D`, in the first factor. -/
def prodTorus : CartanDatum ι (X × T) (Y × T') where
  pairing := D.pairing.compl₁₂ (.fst ℤ X T) (.fst ℤ Y T') + p.compl₁₂ (.snd ℤ X T) (.snd ℤ Y T')
  root i := (D.root i, 0)
  coroot i := (D.coroot i, 0)
  linearIndependent_root :=
    D.linearIndependent_root.map' (.inl ℤ X T) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  linearIndependent_coroot :=
    D.linearIndependent_coroot.map' (.inl ℤ Y T') (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  pairing_root_coroot_self i := by simp
  pairing_root_coroot_nonpos hij := by simpa using D.cartan_nonpos hij
  symmetrizer := D.symmetrizer
  symmetrizer_pos := D.symmetrizer_pos
  symmetrizer_mul_pairing i j := by simpa using D.symmetrizer_mul_cartan i j

-- `(rfl)`, not `rfl`: the body of `prodTorus` is not exposed.
@[simp]
lemma prodTorus_pairing_apply (x : X × T) (y : Y × T') :
    (D.prodTorus p).pairing x y = D.pairing x.1 y.1 + p x.2 y.2 := (rfl)

@[simp] lemma prodTorus_root (i : ι) : (D.prodTorus p).root i = (D.root i, 0) := (rfl)

@[simp] lemma prodTorus_coroot (i : ι) : (D.prodTorus p).coroot i = (D.coroot i, 0) := (rfl)

@[simp] lemma prodTorus_symmetrizer : (D.prodTorus p).symmetrizer = D.symmetrizer := (rfl)

/-- A product with a torus has the same Cartan matrix. -/
@[simp]
lemma prodTorus_cartan : (D.prodTorus p).cartan = D.cartan := by
  ext i j
  rw [cartan_apply, prodTorus_pairing_apply, prodTorus_root, prodTorus_coroot]
  simp

end ProdTorus

/-! ### Central coweights -/

/-- The **central coweights** of a Cartan datum: the coweights on which every simple root
vanishes. -/
def centralCoweights : Submodule ℤ Y := ⨅ i, LinearMap.ker (D.pairing (D.root i))

@[simp]
lemma mem_centralCoweights {y : Y} :
    y ∈ D.centralCoweights ↔ ∀ i, D.pairing (D.root i) y = 0 := by
  simp [centralCoweights]

/-- The restriction of a weight to the central coweights. -/
def restrictCentral : X →ₗ[ℤ] Dual ℤ D.centralCoweights :=
  (LinearMap.lcomp ℤ ℤ D.centralCoweights.subtype) ∘ₗ D.pairing

@[simp]
lemma restrictCentral_apply (x : X) (z : D.centralCoweights) :
    D.restrictCentral x z = D.pairing x z := (rfl)

/-- The simple roots vanish on the central coweights. -/
@[simp]
lemma restrictCentral_root (i : ι) : D.restrictCentral (D.root i) = 0 := by
  ext z
  simpa using D.mem_centralCoweights.mp z.property i

section Finite

variable [Finite ι]

/-- **The central coweights are a direct summand of the coweights**: the quotient embeds in `ℤ^ι` by
the values of the simple roots, so it is free. -/
theorem exists_comp_subtype_centralCoweights_eq_id :
    ∃ s : Y →ₗ[ℤ] D.centralCoweights, s ∘ₗ D.centralCoweights.subtype = .id := by
  let f : Y →ₗ[ℤ] ι → ℤ := LinearMap.pi fun i ↦ D.pairing (D.root i)
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hg' (y : Y) : f (g (f.rangeRestrict y)) = f y :=
    congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict y))
  refine ⟨(LinearMap.id - g ∘ₗ f.rangeRestrict).codRestrict _ fun y ↦
    D.mem_centralCoweights.mpr fun i ↦ ?_, LinearMap.ext fun z ↦ Subtype.ext ?_⟩
  · have h : f.rangeRestrict (z : Y) = 0 :=
      Subtype.ext (funext (D.mem_centralCoweights.mp z.property))
    simp [h]
  · have h : D.pairing (D.root i) (g (f.rangeRestrict y)) = D.pairing (D.root i) y :=
      congrFun (hg' y) i
    simp [h]

/-- **The lattice of central coweights is reflexive**, as a direct summand of `Y`. -/
instance isReflexive_centralCoweights : IsReflexive ℤ D.centralCoweights :=
  have : IsReflexive ℤ Y := .of_isPerfPair D.pairing.flip
  have ⟨_, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  .of_split _ _ hs

/-- **Every functional on the central coweights is the restriction of a weight.** -/
theorem restrictCentral_surjective : Surjective D.restrictCentral := fun φ ↦ by
  obtain ⟨s, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left D.pairing).surjective (φ ∘ₗ s)
  refine ⟨x, LinearMap.ext fun z ↦ ?_⟩
  rw [restrictCentral_apply, hx]
  exact congrArg φ (LinearMap.congr_fun hs z)

omit [Finite ι] in
/-- A weight which vanishes on the common kernel of finitely many simple roots has a nonzero
multiple in their span. -/
private theorem exists_smul_mem_span_image_root (s : Finset ι) {x : X}
    (hx : ∀ y, (∀ i ∈ s, D.pairing (D.root i) y = 0) → D.pairing x y = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (D.root '' s) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have h : x = 0 := (LinearMap.IsPerfPair.bijective_left D.pairing).injective
      (LinearMap.ext fun y ↦ by simpa using hx y (by simp))
    exact ⟨1, one_ne_zero, by simp [h]⟩
  | insert i s _ ih =>
    have hle : Submodule.span ℤ (D.root '' s) ≤ Submodule.span ℤ (D.root '' ↑(insert i s)) :=
      Submodule.span_mono (Set.image_mono (by simp))
    by_cases h : ∀ y, (∀ j ∈ s, D.pairing (D.root j) y = 0) → D.pairing (D.root i) y = 0
    · obtain ⟨m, hm, hmx⟩ := ih fun y hy ↦
        hx y ((Finset.forall_mem_insert _ _ _).mpr ⟨h y hy, hy⟩)
      exact ⟨m, hm, hle hmx⟩
    · push Not at h
      obtain ⟨y, hy, ha⟩ := h
      -- subtract a multiple of `αᵢ` from a multiple of `x`, so that the difference vanishes at `y`
      obtain ⟨m, hm, hmx⟩ := ih
        (x := D.pairing (D.root i) y • x - D.pairing x y • D.root i) fun z hz ↦ by
          have h := hx (D.pairing (D.root i) y • z - D.pairing (D.root i) z • y)
            ((Finset.forall_mem_insert _ _ _).mpr
              ⟨by simp [mul_comm], fun j hj ↦ by simp [hz j hj, hy j hj]⟩)
          simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply,
            LinearMap.smul_apply] at h ⊢
          linarith
      refine ⟨m * D.pairing (D.root i) y, mul_ne_zero hm ha, ?_⟩
      have h : (m * D.pairing (D.root i) y) • x =
          m • (D.pairing (D.root i) y • x - D.pairing x y • D.root i) +
            (m * D.pairing x y) • D.root i := by module
      rw [h]
      exact add_mem (hle hmx)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩))

/-- **The kernel of `X → Z^∨`**: a weight vanishes on the central coweights exactly when a nonzero
multiple of it is in the root lattice. The Cartan matrix may be singular. -/
theorem restrictCentral_eq_zero_iff {x : X} :
    D.restrictCentral x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (Set.range D.root) := by
  constructor
  · intro hx
    have := Fintype.ofFinite ι
    simpa using D.exists_smul_mem_span_image_root Finset.univ (x := x) fun y hy ↦
      LinearMap.congr_fun hx ⟨y, D.mem_centralCoweights.mpr fun i ↦ hy i (Finset.mem_univ i)⟩
  · rintro ⟨m, hm, hmx⟩
    have hle : Submodule.span ℤ (Set.range D.root) ≤ LinearMap.ker D.restrictCentral :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
    ext z
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp (hle hmx)) z
    rw [map_smul, LinearMap.smul_apply, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h).resolve_left hm

end Finite

section Fintype

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The root `αⱼ` pairs with `∑ᵢ cᵢ hᵢ` to the `j`-th entry of `Aᵀ c`. -/
private lemma pairing_root_sum_smul_coroot (c : ι → ℤ) (j : ι) :
    D.pairing (D.root j) (∑ i, c i • D.coroot i) = (D.cartanᵀ *ᵥ c) j := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **`det A` times a coweight is the sum of a combination of coroots and a central coweight.** -/
theorem exists_det_smul_eq_sum_smul_coroot_add (y : Y) :
    ∃ c : ι → ℤ, ∃ z ∈ D.centralCoweights, D.cartan.det • y = ∑ i, c i • D.coroot i + z := by
  let c : ι → ℤ := D.cartanᵀ.adjugate *ᵥ fun i ↦ D.pairing (D.root i) y
  refine ⟨c, D.cartan.det • y - ∑ i, c i • D.coroot i,
    D.mem_centralCoweights.mpr fun j ↦ ?_, by abel⟩
  rw [map_sub, pairing_root_sum_smul_coroot, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

variable (hdet : D.cartan.det ≠ 0)
include hdet

/-- A combination of the simple coroots on which every root vanishes is trivial. -/
theorem eq_zero_of_sum_smul_coroot_mem_centralCoweights {c : ι → ℤ}
    (hc : ∑ i, c i • D.coroot i ∈ D.centralCoweights) : c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := D.cartanᵀ) (by rwa [Matrix.det_transpose])
    (funext fun j ↦ by
      rw [← pairing_root_sum_smul_coroot]; exact D.mem_centralCoweights.mp hc j)

/-! ### The simply connected cover times a torus -/

/-- The **simply connected cover of a Cartan datum times a torus**, for a datum with nonsingular
Cartan matrix `A`: the product of the simply connected datum of `A` with the torus whose
cocharacters are the central coweights of `D`. -/
noncomputable def simplyConnectedCover :
    CartanDatum ι (Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights) ((ι → ℤ) × D.centralCoweights) :=
  (simplyConnected D.cartan D.symmetrizer D.cartan_apply_self (fun _ _ ↦ D.cartan_nonpos)
    D.symmetrizer_pos D.symmetrizer_mul_cartan hdet).prodTorus .id

@[simp]
lemma simplyConnectedCover_pairing_apply (x : Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights)
    (y : (ι → ℤ) × D.centralCoweights) :
    (D.simplyConnectedCover hdet).pairing x y = x.1 y.1 + x.2 y.2 := by
  simp [simplyConnectedCover]

-- `(rfl)`, not `rfl`: the body of `simplyConnectedCover` is not exposed.
lemma simplyConnectedCover_root (j : ι) : (D.simplyConnectedCover hdet).root j =
    ((simplyConnected D.cartan D.symmetrizer D.cartan_apply_self (fun _ _ ↦ D.cartan_nonpos)
      D.symmetrizer_pos D.symmetrizer_mul_cartan hdet).root j, 0) := (rfl)

@[simp]
lemma simplyConnectedCover_coroot (i : ι) :
    (D.simplyConnectedCover hdet).coroot i = (Pi.single i 1, 0) := by
  simp [simplyConnectedCover]

@[simp]
lemma simplyConnectedCover_symmetrizer :
    (D.simplyConnectedCover hdet).symmetrizer = D.symmetrizer := by
  simp [simplyConnectedCover]

/-- The **morphism from the simply connected cover times a torus** to a Cartan datum. On coweights
it is `(c, z) ↦ ∑ᵢ cᵢ hᵢ + z`. -/
noncomputable def simplyConnectedCoverHom : Hom (D.simplyConnectedCover hdet) D where
  toLinearMap := (Fintype.linearCombination ℤ D.coroot).coprod D.centralCoweights.subtype
  map_coroot i := by simp [Fintype.linearCombination_apply_single]
  pairing_root_map i y := by
    rw [LinearMap.coprod_apply, map_add, Fintype.linearCombination_apply,
      simplyConnectedCover_root, simplyConnectedCover_pairing_apply, simplyConnected_root_apply]
    simp [mul_comm, D.mem_centralCoweights.mp y.2.property i]
  symmetrizer_eq := by simp

@[simp]
lemma simplyConnectedCoverHom_apply (y : (ι → ℤ) × D.centralCoweights) :
    (D.simplyConnectedCoverHom hdet).toLinearMap y = ∑ i, y.1 i • D.coroot i + y.2 := by
  simp [simplyConnectedCoverHom, Fintype.linearCombination_apply]

/-- **The coordinates of a weight in the simply connected cover times a torus**: its pairings with
the simple coroots, and its restriction to the central coweights. -/
@[simp]
theorem weightMap_simplyConnectedCoverHom_apply (x : X) :
    (D.simplyConnectedCoverHom hdet).weightMap x =
      (D.pairing x ∘ₗ Fintype.linearCombination ℤ D.coroot, D.restrictCentral x) := by
  refine (LinearMap.congr_fun ((D.simplyConnectedCoverHom hdet).eq_weightMap (g :=
    LinearMap.prod (LinearMap.lcomp ℤ ℤ (Fintype.linearCombination ℤ D.coroot) ∘ₗ D.pairing)
      D.restrictCentral) fun x y ↦ ?_) x).symm
  simp [Fintype.linearCombination_apply]

/-- The morphism from the simply connected cover times a torus is injective on coweights. -/
theorem simplyConnectedCoverHom_injective :
    Injective (D.simplyConnectedCoverHom hdet).toLinearMap := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  rw [simplyConnectedCoverHom_apply, add_eq_zero_iff_eq_neg] at hy
  have h1 : y.1 = 0 := D.eq_zero_of_sum_smul_coroot_mem_centralCoweights hdet
    (hy ▸ neg_mem y.2.property)
  refine Prod.ext h1 (Subtype.ext ?_)
  simpa [h1] using hy

omit hdet in
/-- **The cokernel of the morphism on coweights is killed by `det A`.** -/
theorem det_smul_mem_range_simplyConnectedCoverHom (hdet : D.cartan.det ≠ 0) (y : Y) :
    D.cartan.det • y ∈ LinearMap.range (D.simplyConnectedCoverHom hdet).toLinearMap := by
  obtain ⟨c, z, hz, h⟩ := D.exists_det_smul_eq_sum_smul_coroot_add y
  exact ⟨(c, ⟨z, hz⟩), by simp [h]⟩

/-- **The weights embed in the weights of the simply connected cover times a torus**:
`X ⊆ P ⊕ Z^∨`. -/
theorem weightMap_simplyConnectedCoverHom_injective :
    Injective (D.simplyConnectedCoverHom hdet).weightMap := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨w, hw⟩ := D.det_smul_mem_range_simplyConnectedCoverHom hdet y
  refine mul_left_cancel₀ hdet ?_
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← hw, ← Hom.pairing_weightMap, hx]
  simp

/-- **`P` is the saturation of the root lattice in `P ⊕ Z^∨`**: a weight of the simply connected
cover times a torus has a nonzero multiple in the root lattice exactly when its component in `Z^∨`
vanishes. -/
theorem exists_smul_mem_span_root_simplyConnectedCover_iff
    {x : Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights} :
    (∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (Set.range (D.simplyConnectedCover hdet).root)) ↔
      x.2 = 0 := by
  rw [← (D.simplyConnectedCover hdet).restrictCentral_eq_zero_iff]
  have hmem {y : (ι → ℤ) × D.centralCoweights} :
      y ∈ (D.simplyConnectedCover hdet).centralCoweights ↔ y.1 = 0 := by
    rw [mem_centralCoweights]
    simp only [← (D.simplyConnectedCoverHom hdet).pairing_root_map, simplyConnectedCoverHom_apply]
    rw [← mem_centralCoweights, add_mem_cancel_right y.2.property]
    exact ⟨D.eq_zero_of_sum_smul_coroot_mem_centralCoweights hdet, fun h ↦ by simp [h]⟩
  constructor
  · intro h
    ext z
    simpa using LinearMap.congr_fun h ⟨(0, z), hmem.mpr rfl⟩
  · intro h
    ext y
    simp [h, hmem.mp y.property]

end Fintype

/-! ### The case of `GL₂` -/

section GLTwo

/-- The **Cartan datum of `GL₂`**: the coweight lattice is `ℤ²`, the weight lattice is its dual, the
simple root is `e₁* - e₂*` and the simple coroot is `e₁ - e₂`. -/
noncomputable def glTwo : CartanDatum Unit (Dual ℤ (Fin 2 → ℤ)) (Fin 2 → ℤ) :=
  rankOne (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 - LinearMap.proj 1)
    (Pi.single 0 1 - Pi.single 1 1) (by simp)

@[simp]
lemma glTwo_pairing_apply (x : Dual ℤ (Fin 2 → ℤ)) (y : Fin 2 → ℤ) :
    glTwo.pairing x y = x y := by
  simp [glTwo]

@[simp]
lemma glTwo_root_apply (i : Unit) (y : Fin 2 → ℤ) : glTwo.root i y = y 0 - y 1 := by
  simp [glTwo]

@[simp]
lemma glTwo_coroot (i : Unit) : glTwo.coroot i = Pi.single 0 1 - Pi.single 1 1 := by
  simp [glTwo]

lemma det_cartan_glTwo : glTwo.cartan.det = 2 := by
  simp [Matrix.det_unique]

/-- The central coweights of `GL₂` are the multiples of `e₁ + e₂`. -/
lemma mem_centralCoweights_glTwo {y : Fin 2 → ℤ} : y ∈ glTwo.centralCoweights ↔ y 0 = y 1 := by
  simp [sub_eq_zero]

/-- **The weights of `GL₂` in its simply connected cover times a torus**, `SL₂ × 𝔾ₘ`: in the
coordinates `n`, the value at the coroot, and `c`, the value at the central coweight `e₁ + e₂`, they
are the pairs with `n ≡ c mod 2`. The weight `(a, b)` of `GL₂` has `n = a - b` and `c = a + b`. -/
theorem mem_range_weightMap_simplyConnectedCoverHom_glTwo_iff (hdet : glTwo.cartan.det ≠ 0)
    {x : Dual ℤ (Unit → ℤ) × Dual ℤ glTwo.centralCoweights} :
    x ∈ LinearMap.range (glTwo.simplyConnectedCoverHom hdet).weightMap ↔
      x.1 1 ≡ x.2 ⟨1, mem_centralCoweights_glTwo.mpr rfl⟩ [ZMOD 2] := by
  have h1 : (1 : Fin 2 → ℤ) = Pi.single 0 1 + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  constructor
  · rintro ⟨w, rfl⟩
    rw [weightMap_simplyConnectedCoverHom_apply]
    refine (Int.modEq_iff_dvd.mpr ⟨w (Pi.single 1 1), ?_⟩)
    simp only [restrictCentral_apply, glTwo_pairing_apply, LinearMap.comp_apply,
      Fintype.linearCombination_apply, Finset.univ_unique, Finset.sum_singleton, glTwo_coroot,
      Pi.one_apply, one_smul, h1, map_add, map_sub]
    ring
  · intro h
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
    -- the weight `(n + k, k)`, where `c = n + 2k`
    refine ⟨(x.1 1 + k) • LinearMap.proj 0 + k • LinearMap.proj 1, ?_⟩
    rw [weightMap_simplyConnectedCoverHom_apply]
    refine Prod.ext (LinearMap.ext fun c ↦ ?_) (LinearMap.ext fun z ↦ ?_)
    · have hc : c = c () • (1 : Unit → ℤ) := by ext; simp
      rw [hc, map_smul, map_smul]
      simp [Fintype.linearCombination_apply]
    · have hz : z = (z : Fin 2 → ℤ) 0 •
          (⟨1, mem_centralCoweights_glTwo.mpr rfl⟩ : glTwo.centralCoweights) := by
        have := mem_centralCoweights_glTwo.mp z.property
        ext i; fin_cases i <;> simp [this]
      rw [hz, map_smul, map_smul]
      congr 1
      simp only [restrictCentral_apply, glTwo_pairing_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Pi.one_apply, smul_eq_mul]
      linarith

/-- The weight `(1, 0)` of `SL₂ × 𝔾ₘ` is not a weight of `GL₂`, although the two data have the same
simply connected cover times a torus. -/
example (hdet : glTwo.cartan.det ≠ 0) : (LinearMap.proj (), 0) ∉
    LinearMap.range (glTwo.simplyConnectedCoverHom hdet).weightMap := by
  rw [mem_range_weightMap_simplyConnectedCoverHom_glTwo_iff]
  simp [Int.modEq_iff_dvd]

end GLTwo

end TauCeti.CartanDatum
