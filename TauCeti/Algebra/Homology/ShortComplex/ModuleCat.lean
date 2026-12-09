/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Dual.FiniteProjective
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Homology of short complexes of modules

For a short complex `X₁ ⟶ X₂ ⟶ X₃` of modules, its homology is the kernel of the second map
modulo the range of the first.  The projection of Mathlib's explicit left homology data
`S.moduleCatLeftHomologyData` from the kernel onto the homology is surjective, and identifies two
elements exactly when their difference is in the range of the first map
(`CategoryTheory.ShortComplex.moduleCatLeftHomologyData_π_hom_eq_iff`).  A cycle `c` gives the
linear map `r ↦ [r • c]` into the homology (`CategoryTheory.ShortComplex.moduleCatCycleMap`), whose
kernel consists of the `r` with `r • c` a boundary, and which is onto when every cycle differs
from a multiple of `c` by a boundary.  For the short complex `moduleCatMk f g hfg` of two linear
maps, the class of a cycle of `g` is `CategoryTheory.ShortComplex.moduleCatMkHomologyπ`, which is
onto and vanishes exactly on the range of `f`.  When the third term is
torsion-free, a vector with a regular multiple in that range is a cycle
(`CategoryTheory.ShortComplex.mem_ker_g_of_smul_mem_range_f`).  This file also records two
finiteness consequences of that description:

* over a ring for which the middle module is noetherian, the homology is finitely generated;
* over a ring satisfying the strong rank condition, when the middle term is finite, the
  homology has rank at most that of the middle term; if the ring also satisfies rank-nullity
  (for instance a division ring or a commutative domain), the rank of the homology plus the rank
  of the range of the first map is the rank of the kernel of the second.

It also defines the `A`-dual `X₃* ⟶ X₂* ⟶ X₁*` of a short complex of left `A`-modules, a short
complex of right `A`-modules (`CategoryTheory.ShortComplex.moduleCatOpDual`), and shows that the
dual of a short exact sequence is short exact when every functional on `X₁` extends to `X₂`
(`CategoryTheory.ShortComplex.ShortExact.moduleCatOpDual`). Finally, it identifies the two maps of
Mathlib's conjugated short complex `ModuleCat.shortComplexOfConj`
(`ModuleCat.shortComplexOfConj_f`, `ModuleCat.shortComplexOfConj_g`); the first is a monomorphism
when the original map is injective (`ModuleCat.mono_shortComplexOfConj_f`).

Lastly, for an element `a` of the ring, the property of fixing no nonzero vector passes back along
an injective linear map (`LinearMap.eq_zero_of_smul_eq_self_of_injective`) and forward along a
surjective one with finite source (`LinearMap.eq_zero_of_smul_eq_self_of_surjective`). So both
ends of a short exact sequence whose middle term is finite, killed by `n` and fixes no nonzero
vector under `a` have these properties too
(`ShortExact.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self`).

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Sections 1.1 and 1.3.
-/

public section

open CategoryTheory Limits Module Cardinal

universe u v

namespace LinearMap

variable {A M N : Type*} [Semiring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- If `a` fixes no nonzero vector of `N`, it fixes no nonzero vector of a module mapped
injectively into `N`. -/
theorem eq_zero_of_smul_eq_self_of_injective (f : M →ₗ[A] N) (hf : Function.Injective f) {a : A}
    (ha : ∀ n : N, a • n = n → n = 0) (m : M) (hm : a • m = m) : m = 0 :=
  hf (by rw [map_zero]; exact ha _ (by rw [← map_smul, hm]))

/-- If `a` fixes no nonzero vector of a finite module `M`, it fixes no nonzero vector of a quotient
of `M`. The map `x ↦ a • x - x` is injective on the finite module `M`, hence surjective, so it is
surjective, hence injective, on the finite quotient. -/
theorem eq_zero_of_smul_eq_self_of_surjective [Finite M] (f : M →ₗ[A] N)
    (hf : Function.Surjective f) {a : A} (ha : ∀ m : M, a • m = m → m = 0) (n : N)
    (hn : a • n = n) : n = 0 := by
  have : Finite N := .of_surjective _ hf
  -- The additive maps `x ↦ a • x - x` on `M` and on `N`.
  let uM : M →+ M := DistribSMul.toAddMonoidHom M a - AddMonoidHom.id M
  let uN : N →+ N := DistribSMul.toAddMonoidHom N a - AddMonoidHom.id N
  have huM : Function.Surjective uM :=
    Finite.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun m hm ↦
      ha m (by simpa [uM, sub_eq_zero] using hm))
  have huN : Function.Injective uN := by
    refine Finite.injective_iff_surjective.2 fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨x', rfl⟩ := huM x
    exact ⟨f x', by simp [uM, uN]⟩
  exact (injective_iff_map_eq_zero _).1 huN n (by simp [uN, hn])

end LinearMap

namespace CategoryTheory.ShortComplex

/-- The homology of a short complex of modules with noetherian middle term is finitely generated. -/
theorem finite_homology {k : Type u} [Ring k] (S : ShortComplex (ModuleCat.{v} k))
    [IsNoetherian k S.X₂] : Module.Finite k S.homology :=
  -- The homology object of `S.moduleCatLeftHomologyData` is this quotient by construction.
  have : Module.Finite k S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  .equiv S.moduleCatHomologyIso.toLinearEquiv.symm

/-- If the next term of a short complex of modules is torsion-free, a vector a regular multiple of
which is a boundary is a cycle. -/
theorem mem_ker_g_of_smul_mem_range_f {R : Type u} [Ring R] {S : ShortComplex (ModuleCat.{v} R)}
    [Module.IsTorsionFree R S.X₃] {x : S.X₂} {r : R} (hr : IsRegular r)
    (hx : r • x ∈ LinearMap.range S.f.hom) : x ∈ LinearMap.ker S.g.hom := by
  obtain ⟨y, hy⟩ := hx
  have : r • S.g.hom x = 0 := by
    rw [← map_smul, ← hy]
    exact S.moduleCat_zero_apply y
  exact hr.smul_eq_zero_iff_right.1 this

variable {k : Type u} [Ring k] [StrongRankCondition k]

/-- For a short complex `X₁ ⟶ X₂ ⟶ X₃` of modules with `X₂` finite, over a ring satisfying
rank-nullity and the strong rank condition (for instance a division ring or a commutative domain),
the rank of the homology plus the rank of `im f` is the rank of `ker g`. -/
theorem finrank_homology_add_finrank_range_f [HasRankNullity.{v} k]
    (S : ShortComplex (ModuleCat.{v} k)) [Module.Finite k S.X₂] :
    finrank k S.homology + finrank k (LinearMap.range S.f.hom) =
      finrank k (LinearMap.ker S.g.hom) := by
  have hle : LinearMap.range S.f.hom ≤ LinearMap.ker S.g.hom := by
    rintro _ ⟨y, rfl⟩
    exact S.moduleCat_zero_apply y
  -- Rank-nullity for the boundaries inside the cycles, at the level of cardinal ranks: the cycles
  -- need not be finitely generated, but their rank is finite as a submodule of `X₂`.
  have h := (LinearMap.range S.moduleCatToCycles).rank_quotient_add_rank
  have hK : Module.rank k (LinearMap.ker S.g.hom) < ℵ₀ :=
    (Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 k S.X₂)
  rw [← h, add_lt_aleph0_iff] at hK
  rw [S.moduleCatHomologyIso.toLinearEquiv.finrank_eq, moduleCatLeftHomologyData_H,
    ← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
    ← LinearMap.range_codRestrict _ _ S.moduleCat_zero_apply]
  simp only [finrank, ← h, toNat_add hK.1 hK.2]

/-- The homology of a short complex of modules with finite middle term, over a ring satisfying
the strong rank condition, has rank at most that of the middle term. -/
theorem finrank_homology_le_finrank_X₂ (S : ShortComplex (ModuleCat.{v} k)) [Module.Finite k S.X₂] :
    finrank k S.homology ≤ finrank k S.X₂ := by
  rw [S.moduleCatHomologyIso.toLinearEquiv.finrank_eq, moduleCatLeftHomologyData_H]
  exact toNat_le_toNat ((rank_quotient_le _).trans (Submodule.rank_le _))
    (Module.rank_lt_aleph0 k S.X₂)

section LeftHomologyData

variable {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{v} R))

/-- Two cycles of a short complex of modules have the same class in the explicit left homology
exactly when their difference is a boundary. -/
lemma moduleCatLeftHomologyData_π_hom_eq_iff (c c' : LinearMap.ker S.g.hom) :
    S.moduleCatLeftHomologyData.π.hom c = S.moduleCatLeftHomologyData.π.hom c' ↔
      ∃ y, S.f.hom y = (c : S.X₂) - c' :=
  (Submodule.Quotient.eq _).trans
    ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

/-- Every class of the explicit left homology of a short complex of modules is the class of a
cycle. -/
lemma moduleCatLeftHomologyData_π_hom_surjective :
    Function.Surjective S.moduleCatLeftHomologyData.π.hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The linear map sending `r : R` to the homology class of `r • c`, for a cycle `c` of a short
complex of modules. -/
noncomputable def moduleCatCycleMap (c : LinearMap.ker S.g.hom) : R →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom ∘ₗ
    LinearMap.toSpanSingleton R _ (S.moduleCatLeftHomologyData.π.hom c)

/-- The cycle map sends `r` to the image of the class of `r • c` in the explicit
cycles-modulo-boundaries model of the homology. -/
lemma moduleCatCycleMap_apply (c : LinearMap.ker S.g.hom) (r : R) :
    S.moduleCatCycleMap c r =
      S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom (r • c)) := by
  simp [moduleCatCycleMap]

/-- An element maps to zero under the cycle map of `c` exactly when its multiple of `c` is a
boundary. -/
@[simp]
lemma moduleCatCycleMap_apply_eq_zero_iff (c : LinearMap.ker S.g.hom) (r : R) :
    S.moduleCatCycleMap c r = 0 ↔ r • (c : S.X₂) ∈ LinearMap.range S.f.hom := by
  rw [moduleCatCycleMap_apply]
  refine (S.moduleCatHomologyIso.toLinearEquiv.symm.map_eq_zero_iff).trans ?_
  rw [← map_zero S.moduleCatLeftHomologyData.π.hom, moduleCatLeftHomologyData_π_hom_eq_iff]
  simp [LinearMap.mem_range]

/-- The class of a cycle `c` generates the homology, in the sense that the cycle map of `c` is
surjective, as soon as every cycle differs from a multiple of `c` by a boundary. -/
theorem moduleCatCycleMap_surjective (c : LinearMap.ker S.g.hom)
    (hgen : ∀ z : LinearMap.ker S.g.hom,
      ∃ r : R, (z : S.X₂) - r • (c : S.X₂) ∈ LinearMap.range S.f.hom) :
    Function.Surjective (S.moduleCatCycleMap c) := by
  intro y
  obtain ⟨w, hw⟩ := S.moduleCatLeftHomologyData_π_hom_surjective (S.moduleCatHomologyIso.hom y)
  obtain ⟨r, b, hb⟩ := hgen w
  refine ⟨r, ?_⟩
  rw [moduleCatCycleMap_apply, ← (S.moduleCatLeftHomologyData_π_hom_eq_iff w (r • c)).2 ⟨b, hb⟩,
    hw, Iso.hom_inv_id_apply]

section ModuleCatMk

variable {X₁ X₂ X₃ : Type v} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃] [Module R X₁]
  [Module R X₂] [Module R X₃] (f : X₁ →ₗ[R] X₂) (g : X₂ →ₗ[R] X₃) (hfg : g ∘ₗ f = 0)

/-- The homology class of a cycle of `g` in the homology of the short complex
`CategoryTheory.ShortComplex.moduleCatMk f g hfg`. -/
noncomputable def moduleCatMkHomologyπ : LinearMap.ker g →ₗ[R] (moduleCatMk f g hfg).homology :=
  (moduleCatMk f g hfg).moduleCatHomologyIso.inv.hom ∘ₗ
    (moduleCatMk f g hfg).moduleCatLeftHomologyData.π.hom

/-- Every homology class of `CategoryTheory.ShortComplex.moduleCatMk f g hfg` is the class of a
cycle of `g`. -/
theorem moduleCatMkHomologyπ_surjective : Function.Surjective (moduleCatMkHomologyπ f g hfg) :=
  (moduleCatMk f g hfg).moduleCatHomologyIso.symm.toLinearEquiv.surjective.comp
    (moduleCatMk f g hfg).moduleCatLeftHomologyData_π_hom_surjective

/-- The class of a cycle of `g` vanishes exactly when the cycle is in the range of `f`. -/
theorem moduleCatMkHomologyπ_eq_zero_iff (z : LinearMap.ker g) :
    moduleCatMkHomologyπ f g hfg z = 0 ↔ (z : X₂) ∈ LinearMap.range f := by
  -- The class of `z` in the explicit left homology vanishes exactly when `z - 0` is a boundary.
  have h := (moduleCatMk f g hfg).moduleCatLeftHomologyData_π_hom_eq_iff z 0
  simp only [map_zero, ZeroMemClass.coe_zero, sub_zero, moduleCatMk_f] at h
  exact ((moduleCatMk f g hfg).moduleCatHomologyIso.toLinearEquiv.symm.map_eq_zero_iff
    (x := (moduleCatMk f g hfg).moduleCatLeftHomologyData.π.hom z)).trans
    (h.trans LinearMap.mem_range.symm)

end ModuleCatMk

end LeftHomologyData

section OpDual

variable {A : Type u} [Ring A] (S : ShortComplex (ModuleCat.{v} A))

/-- The `A`-dual `X₃* ⟶ X₂* ⟶ X₁*` of a short complex of left `A`-modules, a short complex of
right `A`-modules, that is, of `Aᵐᵒᵖ`-modules. Both maps are precomposition. The body is exposed so
that the `simps` lemmas for the two maps can be stated between the dual modules. -/
@[expose, simps X₁ X₂ X₃ f g]
noncomputable def moduleCatOpDual : ShortComplex (ModuleCat.{max u v} Aᵐᵒᵖ) where
  X₁ := ModuleCat.of Aᵐᵒᵖ (Module.Dual A S.X₃)
  X₂ := ModuleCat.of Aᵐᵒᵖ (Module.Dual A S.X₂)
  X₃ := ModuleCat.of Aᵐᵒᵖ (Module.Dual A S.X₁)
  f := ModuleCat.ofHom (S.g.hom.lcomp Aᵐᵒᵖ A)
  g := ModuleCat.ofHom (S.f.hom.lcomp Aᵐᵒᵖ A)
  zero := by
    ext φ x
    simp [← LinearMap.comp_apply S.g.hom S.f.hom, ← ModuleCat.hom_comp]

/-- The dual of a finitely generated projective middle term is projective. -/
instance [Module.Finite A S.X₂] [Module.Projective A S.X₂] : Projective S.moduleCatOpDual.X₂ := by
  rw [moduleCatOpDual_X₂]
  infer_instance

variable {S}

/-- **Dualizing a short exact sequence**: if every functional on `X₁` extends to `X₂`, the dual
`0 ⟶ X₃* ⟶ X₂* ⟶ X₁* ⟶ 0` of a short exact sequence is short exact. -/
theorem ShortExact.moduleCatOpDual (hS : S.ShortExact)
    (hext : Function.Surjective (S.f.hom.lcomp Aᵐᵒᵖ A)) : S.moduleCatOpDual.ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (((ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact).lcomp_of_surjective A
      hS.moduleCat_surjective_g)
    (LinearMap.lcomp_injective_of_surjective _ hS.moduleCat_surjective_g) hext

end OpDual

/-- **The ends of a short exact sequence stay in the class.** If the middle term of a short exact
sequence of `A`-modules is finite, killed by `n` and fixes no nonzero vector under `a`, then so
are both ends. -/
theorem ShortExact.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self {A : Type*}
    [Ring A] {S : ShortComplex (ModuleCat A)} (hS : S.ShortExact) [_root_.Finite S.X₂] {n : ℕ}
    (hn : ∀ m : S.X₂, n • m = 0) {a : A} (ha : ∀ m : S.X₂, a • m = m → m = 0) :
    (_root_.Finite S.X₁ ∧ (∀ m : S.X₁, n • m = 0) ∧ ∀ m : S.X₁, a • m = m → m = 0) ∧
      (_root_.Finite S.X₃ ∧ (∀ m : S.X₃, n • m = 0) ∧ ∀ m : S.X₃, a • m = m → m = 0) := by
  have hf := hS.moduleCat_injective_f
  have hg := hS.moduleCat_surjective_g
  refine ⟨⟨.of_injective _ hf, fun m ↦ hf ?_, S.f.hom.eq_zero_of_smul_eq_self_of_injective hf ha⟩,
    ⟨.of_surjective _ hg, fun m ↦ ?_, S.g.hom.eq_zero_of_smul_eq_self_of_surjective hg ha⟩⟩
  · rw [map_nsmul, hn, map_zero]
  · obtain ⟨m, rfl⟩ := hg m
    rw [← map_nsmul, hn, map_zero]

end CategoryTheory.ShortComplex

namespace ModuleCat

section Conj

variable {R : Type u} [Ring R] {M N L : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [Module R M] [Module R N] [Module R L] {M' N' L' : Type*} [AddCommGroup M'] [AddCommGroup N']
  [AddCommGroup L'] [Module R M'] [Module R N'] [Module R L'] (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N')
  (eL : L ≃ₗ[R] L') {f : M' →ₗ[R] N'} {g : N' →ₗ[R] L'}

/-- The first map of `ModuleCat.shortComplexOfConj` is `f` conjugated by the equivalences. -/
@[simp]
theorem shortComplexOfConj_f (eq0 : g ∘ₗ f = 0) :
    (shortComplexOfConj eM eN eL f g eq0).f =
      ofHom (eN.symm.toLinearMap ∘ₗ f ∘ₗ eM.toLinearMap) :=
  (rfl)

/-- The second map of `ModuleCat.shortComplexOfConj` is `g` conjugated by the equivalences. -/
@[simp]
theorem shortComplexOfConj_g (eq0 : g ∘ₗ f = 0) :
    (shortComplexOfConj eM eN eL f g eq0).g =
      ofHom (eL.symm.toLinearMap ∘ₗ g ∘ₗ eN.toLinearMap) :=
  (rfl)

/-- The first map of `ModuleCat.shortComplexOfConj` is a monomorphism when `f` is injective. -/
theorem mono_shortComplexOfConj_f (eq0 : g ∘ₗ f = 0) (hf : Function.Injective f) :
    Mono (shortComplexOfConj eM eN eL f g eq0).f := by
  rw [shortComplexOfConj_f, ModuleCat.mono_iff_injective]
  exact eN.symm.injective.comp (hf.comp eM.injective)

end Conj

end ModuleCat
