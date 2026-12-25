/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Colimit.Module.Range
public import TauCeti.NumberTheory.ClassGroup.ZpExtension.Basic
public import TauCeti.RepresentationTheory.BaseChange

/-!
# The norm limit and the extension limit of the class groups of a `ℤ_p`-extension

Let `L / K` be a `ℤ_p`-extension of a number field `K`, with layers `K = K₀ ⊂ K₁ ⊂ ⋯`. Its
`p`-adic class groups are the `ℤ_p`-modules `Aₙ = ℤ_p ⊗ Cl(Kₙ)`; since `Cl(Kₙ)` is finite, `Aₙ`
is canonically the `p`-primary part of `Cl(Kₙ)` (an identification not formalized here). The
layer norms and layer extensions of
`TauCeti.NumberTheory.ClassGroup.ZpExtension.Basic` induce `ℤ_p`-linear maps between them, and
`Γ = Gal(L / K)` acts on each `Aₙ` through its quotient `Gal(Kₙ / K)`. This file assembles them
into the two basic arithmetic modules of Iwasawa theory:

* the **norm limit** `X_∞ = lim Aₙ` along the layer norms (`TauCeti.ZpExtension.classGroupLimit`),
  the limit of the tower `TauCeti.ZpExtension.classGroupTower`, so that the general API of
  `TauCeti.ModuleTower` (projections `limπ`, the universal property `limLift`, `isLimitLimCone`)
  applies to it;
* the **extension limit** `A_∞ = colim Aₙ` along the layer extensions
  (`TauCeti.ZpExtension.classGroupDirectLimit`), a `Module.DirectLimit`.

Before passing to the limits, the two identities between norm and extension hold on the `Aₙ`:
for `n ≤ m`, norming an extended element multiplies it by `p ^ (m - n)`
(`TauCeti.ZpExtension.padicLayerNorm_padicLayerExtend`), and extending a normed element is the
action of the norm element `ν_{m,n} = ∑_{i < p^(m-n)} γ ^ (i pⁿ)` for a topological generator `γ`
of `Γ` (`TauCeti.ZpExtension.padicLayerExtend_padicLayerNorm`).

## Main definitions

* `TauCeti.ZpExtension.padicClassGroup`: the `p`-adic class group `Aₙ = ℤ_p ⊗ Cl(Kₙ)`.
* `TauCeti.ZpExtension.padicLayerNorm`, `TauCeti.ZpExtension.padicLayerExtend`: the norm
  `Aₘ → Aₙ` and the extension `Aₙ → Aₘ` for `n ≤ m`.
* `TauCeti.ZpExtension.padicClassGroupRep`: the action of `Gal(L / K)` on `Aₙ`.
* `TauCeti.ZpExtension.classGroupTower`: the tower `A₀ ← A₁ ← A₂ ← ⋯` along the layer norms.
* `TauCeti.ZpExtension.classGroupLimit`: the norm limit `X_∞ = lim Aₙ`.
* `TauCeti.ZpExtension.classGroupDirectLimit`: the extension limit `A_∞ = colim Aₙ`.

## Main results

* `TauCeti.ZpExtension.padicLayerNorm_padicLayerExtend`: `N ∘ ι = p ^ (m - n)`.
* `TauCeti.ZpExtension.padicLayerExtend_padicLayerNorm`: `ι ∘ N = ν_{m,n}`.
* `TauCeti.ZpExtension.padicLayerNorm_padicLayerNorm`,
  `TauCeti.ZpExtension.padicLayerExtend_padicLayerExtend`: transitivity.
* `TauCeti.ZpExtension.mem_classGroupLimit_iff`: `X_∞` consists of the norm-compatible families.
* `TauCeti.ZpExtension.padicLayerNorm_coe_classGroupLimit`: the coordinates of an element of
  `X_∞` are norm-compatible, `N_{m,n}(x_m) = x_n`.
* `Module.DirectLimit.of_eq_zero_iff`, applied to `TauCeti.ZpExtension.classGroupDirectLimit`:
  an element of `Aₙ` vanishes in `A_∞` exactly when it capitulates in some higher layer.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Definitions 3.2.3, 3.2.18 and 3.2.19.
* L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §13.1.
-/

public section

open NumberField TensorProduct CategoryTheory Opposite

namespace TauCeti

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L) [NumberField K]

/-! ### The `p`-adic class groups of the layers -/

/-- The **`p`-adic class group** `Aₙ = ℤ_p ⊗ Cl(Kₙ)` of the `n`-th layer `Kₙ`, where the ideal
class group `Cl(Kₙ)` of `𝓞 Kₙ` is written additively. As `Cl(Kₙ)` is finite, `Aₙ` is canonically
the `p`-primary part of `Cl(Kₙ)`, now with its `ℤ_p`-module structure. -/
abbrev padicClassGroup (n : ℕ) : Type _ :=
  ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 (E.layer n)))

/-- The **norm** `Aₘ → Aₙ` for `n ≤ m`: the `ℤ_p`-linear map induced by the layer norm
`TauCeti.ZpExtension.layerNorm` on class groups. -/
noncomputable def padicLayerNorm {n m : ℕ} (h : n ≤ m) :
    E.padicClassGroup m →ₗ[ℤ_[p]] E.padicClassGroup n :=
  (E.layerNorm h).toAdditive.toIntLinearMap.baseChange ℤ_[p]

/-- The norm `Aₘ → Aₙ` is the scalar extension to `ℤ_p` of the layer norm on class groups. -/
theorem padicLayerNorm_def {n m : ℕ} (h : n ≤ m) :
    E.padicLayerNorm h = (E.layerNorm h).toAdditive.toIntLinearMap.baseChange ℤ_[p] :=
  (rfl)

/-- The **extension** `Aₙ → Aₘ` for `n ≤ m`: the `ℤ_p`-linear map induced by the layer extension
`TauCeti.ZpExtension.layerExtend` on class groups. -/
noncomputable def padicLayerExtend {n m : ℕ} (h : n ≤ m) :
    E.padicClassGroup n →ₗ[ℤ_[p]] E.padicClassGroup m :=
  (E.layerExtend h).toAdditive.toIntLinearMap.baseChange ℤ_[p]

omit [NumberField K] in
/-- The extension `Aₙ → Aₘ` is the scalar extension to `ℤ_p` of the layer extension on class
groups. -/
theorem padicLayerExtend_def {n m : ℕ} (h : n ≤ m) :
    E.padicLayerExtend h = (E.layerExtend h).toAdditive.toIntLinearMap.baseChange ℤ_[p] :=
  (rfl)

/-- The norm `Aₘ → Aₙ` on a pure tensor `a ⊗ c` is `a ⊗ N(c)`. -/
@[simp]
theorem padicLayerNorm_tmul {n m : ℕ} (h : n ≤ m) (a : ℤ_[p])
    (c : Additive (ClassGroup (𝓞 (E.layer m)))) :
    E.padicLayerNorm h (a ⊗ₜ c) = a ⊗ₜ Additive.ofMul (E.layerNorm h c.toMul) := by
  simp only [padicLayerNorm, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.coe_toAdditive, Function.comp_apply]

omit [NumberField K] in
/-- The extension `Aₙ → Aₘ` on a pure tensor `a ⊗ c` is `a ⊗ ι(c)`. -/
@[simp]
theorem padicLayerExtend_tmul {n m : ℕ} (h : n ≤ m) (a : ℤ_[p])
    (c : Additive (ClassGroup (𝓞 (E.layer n)))) :
    E.padicLayerExtend h (a ⊗ₜ c) = a ⊗ₜ Additive.ofMul (E.layerExtend h c.toMul) := by
  simp only [padicLayerExtend, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.coe_toAdditive, Function.comp_apply]

/-- The norm from a layer to itself is the identity. -/
@[simp]
theorem padicLayerNorm_self (n : ℕ) : E.padicLayerNorm (le_refl n) = LinearMap.id := by
  rw [padicLayerNorm, ← LinearMap.baseChange_id]
  congr 1
  ext c
  simp

omit [NumberField K] in
/-- The extension from a layer to itself is the identity. -/
@[simp]
theorem padicLayerExtend_self (n : ℕ) : E.padicLayerExtend (le_refl n) = LinearMap.id := by
  rw [padicLayerExtend, ← LinearMap.baseChange_id]
  congr 1
  ext c
  simp

/-- **Transitivity of the norm** along `Kₙ ⊆ Kₘ ⊆ Kₖ`. -/
@[simp]
theorem padicLayerNorm_comp_padicLayerNorm {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    E.padicLayerNorm hnm ∘ₗ E.padicLayerNorm hmk = E.padicLayerNorm (hnm.trans hmk) := by
  rw [padicLayerNorm, padicLayerNorm, padicLayerNorm, ← LinearMap.baseChange_comp]
  congr 1
  ext c
  simp

/-- **Transitivity of the norm** along `Kₙ ⊆ Kₘ ⊆ Kₖ`, pointwise. -/
@[simp]
theorem padicLayerNorm_padicLayerNorm {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (x : E.padicClassGroup k) :
    E.padicLayerNorm hnm (E.padicLayerNorm hmk x) = E.padicLayerNorm (hnm.trans hmk) x :=
  LinearMap.congr_fun (E.padicLayerNorm_comp_padicLayerNorm hnm hmk) x

omit [NumberField K] in
/-- **Transitivity of the extension** along `Kₙ ⊆ Kₘ ⊆ Kₖ`. -/
@[simp]
theorem padicLayerExtend_comp_padicLayerExtend {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    E.padicLayerExtend hmk ∘ₗ E.padicLayerExtend hnm = E.padicLayerExtend (hnm.trans hmk) := by
  rw [padicLayerExtend, padicLayerExtend, padicLayerExtend, ← LinearMap.baseChange_comp]
  congr 1
  ext c
  simp

omit [NumberField K] in
/-- **Transitivity of the extension** along `Kₙ ⊆ Kₘ ⊆ Kₖ`, pointwise. -/
@[simp]
theorem padicLayerExtend_padicLayerExtend {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (x : E.padicClassGroup n) :
    E.padicLayerExtend hmk (E.padicLayerExtend hnm x) = E.padicLayerExtend (hnm.trans hmk) x :=
  LinearMap.congr_fun (E.padicLayerExtend_comp_padicLayerExtend hnm hmk) x

/-- **Norming an extended element multiplies it by `p ^ (m - n)`**: for `n ≤ m`, the norm from
`Aₘ` of the extension of `x ∈ Aₙ` is `p ^ (m - n) • x`. -/
@[simp]
theorem padicLayerNorm_padicLayerExtend {n m : ℕ} (h : n ≤ m) (x : E.padicClassGroup n) :
    E.padicLayerNorm h (E.padicLayerExtend h x) = p ^ (m - n) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp [ofMul_pow, ← tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-! ### The Galois action on the `p`-adic class groups -/

/-- The **Galois action** of `Γ = Gal(L / K)` on `Aₙ = ℤ_p ⊗ Cl(Kₙ)`: an automorphism `σ` acts
through its restriction to `Kₙ` by the class-group action `TauCeti.classGroupAction`, so that
`σ [I] = [σ I]`. It is the scalar extension (`Representation.baseChange`) to `ℤ_p` of the
integral representation of `Gal(L / K)` on the additive class group `Cl(Kₙ)`. -/
noncomputable def padicClassGroupRep (n : ℕ) :
    Representation ℤ_[p] Gal(L/K) (E.padicClassGroup n) :=
  Representation.baseChange ℤ_[p]
    ((Representation.ofMulDistribMulAction (MulAut (ClassGroup (𝓞 (E.layer n))))
      (ClassGroup (𝓞 (E.layer n)))).comp
      ((classGroupAction Gal(E.layer n/K) (E.layer n)).comp
        (AlgEquiv.restrictNormalHom (E.layer n))))

omit [NumberField K] in
/-- The Galois action on `Aₙ` is the scalar extension to `ℤ_p` of the action on the additive class
group `Cl(Kₙ)` through restriction to `Kₙ`. -/
theorem padicClassGroupRep_def (n : ℕ) :
    E.padicClassGroupRep n = Representation.baseChange ℤ_[p]
      ((Representation.ofMulDistribMulAction (MulAut (ClassGroup (𝓞 (E.layer n))))
        (ClassGroup (𝓞 (E.layer n)))).comp
        ((classGroupAction Gal(E.layer n/K) (E.layer n)).comp
          (AlgEquiv.restrictNormalHom (E.layer n)))) :=
  (rfl)

omit [NumberField K] in
/-- The Galois action on a pure tensor `a ⊗ c` of `Aₙ` acts on the ideal class `c`. -/
@[simp]
theorem padicClassGroupRep_tmul (n : ℕ) (σ : Gal(L/K)) (a : ℤ_[p])
    (c : Additive (ClassGroup (𝓞 (E.layer n)))) :
    E.padicClassGroupRep n σ (a ⊗ₜ c) =
      a ⊗ₜ Additive.ofMul
        (classGroupAction Gal(E.layer n/K) (E.layer n) (σ.restrictNormal (E.layer n)) c.toMul) := by
  simp only [padicClassGroupRep, Representation.baseChange_apply, LinearMap.baseChange_tmul,
    MonoidHom.coe_comp, Function.comp_apply, Representation.ofMulDistribMulAction_apply_apply,
    MulAut.smul_def, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]

/-- **Extending a normed element is the action of the norm element `ν_{m,n}`**: let `γ` be a
topological generator of `Gal(L / K)`, that is, its `p`-adic integer is a unit. For `n ≤ m` and
`x ∈ Aₘ`, the extension to `Aₘ` of the norm of `x` to `Aₙ` is `∑_{i < p^(m-n)} γ ^ (i pⁿ) • x`. -/
theorem padicLayerExtend_padicLayerNorm {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) (x : E.padicClassGroup m) :
    E.padicLayerExtend h (E.padicLayerNorm h x) =
      ∑ i ∈ Finset.range (p ^ (m - n)), E.padicClassGroupRep m (γ ^ (i * p ^ n)) x := by
  have key : E.padicLayerExtend h ∘ₗ E.padicLayerNorm h =
      ∑ i ∈ Finset.range (p ^ (m - n)), E.padicClassGroupRep m (γ ^ (i * p ^ n)) := by
    ext c
    simp [E.layerExtend_layerNorm_eq_prod_pow h hγ, ofMul_prod, tmul_sum, -map_pow]
  rw [← LinearMap.sum_apply, ← key, LinearMap.comp_apply]

/-! ### The norm limit `X_∞` -/

/-- The **tower of `p`-adic class groups** `A₀ ← A₁ ← A₂ ← ⋯` of a `ℤ_p`-extension, with the
norms `Aₘ → Aₙ` as transition maps. -/
@[expose] noncomputable def classGroupTower : ModuleTower ℤ_[p] where
  obj n := ModuleCat.of ℤ_[p] (E.padicClassGroup n.unop)
  map f := ModuleCat.ofHom (E.padicLayerNorm (leOfHom f.unop))
  map_id n := by
    ext1
    exact E.padicLayerNorm_self n.unop
  map_comp f g := by
    ext1
    exact (E.padicLayerNorm_comp_padicLayerNorm (leOfHom g.unop) (leOfHom f.unop)).symm

/-- The terms of the tower of `p`-adic class groups are the `Aₙ`. -/
@[simp]
theorem classGroupTower_obj (n : ℕ) :
    E.classGroupTower.obj (op n) = ModuleCat.of ℤ_[p] (E.padicClassGroup n) :=
  (rfl)

/-- The composite transition maps of the tower of `p`-adic class groups are the norms. -/
@[simp]
theorem transitionOfLE_classGroupTower {n m : ℕ} (h : n ≤ m) :
    E.classGroupTower.transitionOfLE h = E.padicLayerNorm h := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

/-- The transition maps of the tower of `p`-adic class groups are the norms `Aₙ₊₁ → Aₙ`. -/
@[simp]
theorem transition_classGroupTower (n : ℕ) :
    E.classGroupTower.transition n = E.padicLayerNorm (Nat.le_succ n) := by
  rw [ModuleTower.transition_def]
  rfl

/-- The **norm limit** `X_∞ = lim Aₙ` of the `p`-adic class groups of a `ℤ_p`-extension: the
`ℤ_p`-module of families `(xₙ)` with `xₙ ∈ Aₙ` such that the norm of `xₘ` to `Aₙ` is `xₙ`. It is
the limit of `TauCeti.ZpExtension.classGroupTower`, with projections
`E.classGroupTower.limπ n : X_∞ → Aₙ` and universal property `E.classGroupTower.limLift`. -/
noncomputable abbrev classGroupLimit : Submodule ℤ_[p] E.classGroupTower.Product :=
  E.classGroupTower.lim

/-- A family `(xₙ)` lies in `X_∞` exactly when it is compatible with every norm: `N_{m,n}(xₘ) = xₙ`
for all `n ≤ m`. -/
theorem mem_classGroupLimit_iff {x : ∀ n, E.padicClassGroup n} :
    x ∈ E.classGroupLimit ↔ ∀ ⦃n m : ℕ⦄ (h : n ≤ m), E.padicLayerNorm h (x m) = x n :=
  ⟨fun hx _ _ h ↦ by
      rw [← transitionOfLE_classGroupTower]
      exact E.classGroupTower.transitionOfLE_apply_of_mem_lim hx h,
    fun hx ↦ E.classGroupTower.mem_lim.2 fun n ↦ by
      rw [transition_classGroupTower]
      exact hx (Nat.le_succ n)⟩

/-- **The coordinates of an element of `X_∞` are norm-compatible**: `N_{m,n}(xₘ) = xₙ`. -/
@[simp]
theorem padicLayerNorm_coe_classGroupLimit (x : E.classGroupLimit) {n m : ℕ} (h : n ≤ m) :
    E.padicLayerNorm h ((x : E.classGroupTower.Product) m) = (x : E.classGroupTower.Product) n := by
  rw [← transitionOfLE_classGroupTower]
  exact E.classGroupTower.transitionOfLE_coe_lim x h

/-- The projections `X_∞ → Aₘ → Aₙ` and `X_∞ → Aₙ` agree. -/
@[simp]
theorem padicLayerNorm_comp_limπ {n m : ℕ} (h : n ≤ m) :
    E.padicLayerNorm h ∘ₗ E.classGroupTower.limπ m = E.classGroupTower.limπ n := by
  rw [← transitionOfLE_classGroupTower]
  exact E.classGroupTower.transitionOfLE_comp_limπ h

/-! ### The extension limit `A_∞` -/

omit [NumberField K] in
/-- The `p`-adic class groups form a directed system along the extension maps. -/
instance directedSystem_padicLayerExtend :
    DirectedSystem E.padicClassGroup fun _ _ h ↦ E.padicLayerExtend h where
  map_self _ x := by rw [padicLayerExtend_self, LinearMap.id_apply]
  map_map _ _ _ hnm hmk x := E.padicLayerExtend_padicLayerExtend hnm hmk x

/-- The **extension limit** `A_∞ = colim Aₙ` of the `p`-adic class groups of a `ℤ_p`-extension,
the direct limit along the extension maps `Aₙ → Aₘ`. The image of `x ∈ Aₙ` is
`Module.DirectLimit.of ℤ_[p] ℕ E.padicClassGroup _ n x`, which agrees with the image of its
extension to any higher layer (`Module.DirectLimit.of_f`). It vanishes exactly when `x`
capitulates, that is, when its extension to some higher layer vanishes
(`Module.DirectLimit.of_eq_zero_iff`); maps out of `A_∞` are built with
`Module.DirectLimit.lift`. -/
noncomputable abbrev classGroupDirectLimit : Type _ :=
  Module.DirectLimit E.padicClassGroup fun _ _ h ↦ E.padicLayerExtend h

end ZpExtension

end TauCeti
