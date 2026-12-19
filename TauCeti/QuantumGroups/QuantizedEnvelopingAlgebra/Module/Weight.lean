/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Basic
import TauCeti.Algebra.Module.Submodule.ISupRange

/-!
# Type-1 weight modules and integrable modules

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` (and over `K`, compatibly). For a
weight `λ ∈ X`, the type-1 weight space `M_λ` consists of the vectors on which every `K_y` acts by
`q^⟨λ, y⟩`. A *type-1 weight module* is spanned by its weight spaces; it is *integrable* when, in
addition, every `Eᵢ` and every `Fᵢ` acts locally nilpotently; and it lies in Kashiwara's category
`O_int` when, in addition, every vector is killed by all words of some fixed length in the `Eᵢ`.

The raising operator `Eᵢ` maps `M_λ` to `M_(λ+αᵢ)` and `Fᵢ` maps `M_λ` to `M_(λ-αᵢ)`. For a generic
parameter `q` (nonzero and not a root of unity) the sum of the weight spaces is direct, because
the pairing is perfect, so distinct weights give distinct characters `y ↦ q^⟨λ, y⟩` of `Y`. For
every `q`, the part of a vector `m` of a type-1 weight module along one character is `u • m` for
some `u ∈ U`, so every `U`-submodule of a type-1 weight module is again one. Images and sums of
images of type-1 weight modules, integrable modules and modules in `O_int` under `U`-linear maps
are again of the same kind; in particular the three classes are closed under quotients and
direct sums, and under submodules.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace`: the type-1 weight space `M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule`: `M` is the sum of its `M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable`: a type-1 weight module on which every `Eᵢ`
  and `Fᵢ` acts locally nilpotently.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint`: an integrable module in which every vector is
  killed by all words of some length in the `Eᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.inOint_iff`: the defining properties, with the constructors
  `IsIntegrable.mk`, `InOint.mk` and projections such as
  `IsIntegrable.exists_pow_e_smul_eq_zero` and `InOint.exists_list_prod_e_smul_eq_zero`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_mem_weightSpace`: `Eᵢ M_λ ⊆ M_(λ+αᵢ)` and
  `Fᵢ M_λ ⊆ M_(λ-αᵢ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_weightSpace`: for generic `q` the weight spaces
  are independent.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_smul_eq_sum_of_mem_weightSpace`: the part of a
  finite sum of weight vectors along one character is obtained from the sum by an element of
  `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.of_iSup_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.of_iSup_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.of_iSup_range`: closure under sums of images of
  `U`-linear maps, with the special cases `of_surjective` (quotients) and `directSum`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.submodule`: closure under submodules.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Sections 1–2.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  Section 1.3.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

section Defs

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]


/-- The **type-1 weight space** `M_λ`: the vectors on which every `K_y` acts by `q^⟨λ, y⟩`. -/
def weightSpace (lam : X) : Submodule K M where
  carrier := {m | ∀ y, k D q y • m = q ^ D.pairing lam y • m}
  add_mem' {a b} ha hb y := by rw [smul_add, smul_add, ha y, hb y]
  zero_mem' y := by rw [smul_zero, smul_zero]
  smul_mem' c m hm y := by rw [smul_comm, hm y, smul_comm]

/-- A **type-1 weight module**: the type-1 weight spaces span `M`. -/
def IsTypeOneWeightModule : Prop := ⨆ lam : X, weightSpace D q M lam = ⊤

/-- An **integrable module** (Kashiwara 1993, §1.3): a type-1 weight module on which every `Eᵢ`
and every `Fᵢ` acts locally nilpotently. -/
def IsIntegrable : Prop :=
  IsTypeOneWeightModule D q M ∧
    ∀ i (m : M), (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0

/-- Kashiwara's category **`O_int`** (Kashiwara 1995, Definition 2.3; Kashiwara 1993, §1.3):
integrable modules in which every vector is killed by all words of some length in the `Eᵢ`.
Weight spaces may be infinite-dimensional. -/
def InOint : Prop :=
  IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0

end Defs

variable {D q} {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The defining property of `M_λ`. -/
theorem mem_weightSpace {lam : X} {m : M} :
    m ∈ weightSpace D q M lam ↔ ∀ y, k D q y • m = q ^ D.pairing lam y • m :=
  Iff.rfl

/-- The defining property of a type-1 weight module. -/
theorem isTypeOneWeightModule_iff :
    IsTypeOneWeightModule D q M ↔ ⨆ lam : X, weightSpace D q M lam = ⊤ :=
  Iff.rfl

/-- The defining property of an integrable module. -/
theorem isIntegrable_iff : IsIntegrable D q M ↔ IsTypeOneWeightModule D q M ∧
    ∀ i (m : M), (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0 :=
  Iff.rfl

/-- The defining property of `O_int`. -/
theorem inOint_iff : InOint D q M ↔ IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  Iff.rfl

/-- A weight module on which every `Eᵢ` and `Fᵢ` acts locally nilpotently is integrable. -/
theorem IsIntegrable.mk (h : IsTypeOneWeightModule D q M)
    (he : ∀ i (m : M), ∃ n : ℕ, e D q i ^ n • m = 0)
    (hf : ∀ i (m : M), ∃ n : ℕ, f D q i ^ n • m = 0) : IsIntegrable D q M :=
  ⟨h, fun i m => ⟨he i m, hf i m⟩⟩

/-- An integrable module is a type-1 weight module. -/
theorem IsIntegrable.isTypeOneWeightModule (h : IsIntegrable D q M) :
    IsTypeOneWeightModule D q M :=
  h.1

/-- In an integrable module, `Eᵢ` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_e_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, e D q i ^ n • m = 0 :=
  (h.2 i m).1

/-- In an integrable module, `Fᵢ` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_f_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, f D q i ^ n • m = 0 :=
  (h.2 i m).2

/-- An integrable module in which every vector is killed by all words of some length in the
`Eᵢ` lies in `O_int`. -/
theorem InOint.mk (h : IsIntegrable D q M)
    (he : ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    InOint D q M :=
  ⟨h, he⟩

/-- A module in `O_int` is integrable. -/
theorem InOint.isIntegrable (h : InOint D q M) : IsIntegrable D q M :=
  h.1

/-- In a module in `O_int`, every vector is killed by all words of some length in the `Eᵢ`. -/
theorem InOint.exists_list_prod_e_smul_eq_zero (h : InOint D q M) (m : M) :
    ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  h.2 m

/-- `Eᵢ` raises weights by `αᵢ`: `Eᵢ M_λ ⊆ M_(λ+αᵢ)`. -/
theorem e_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    e D q i • m ∈ weightSpace D q M (lam + D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_e, smul_assoc, mul_smul, hm y, smul_comm (e D q i), smul_smul]
  simp [zpow_add₀ hq, mul_comm]

/-- `Fᵢ` lowers weights by `αᵢ`: `Fᵢ M_λ ⊆ M_(λ-αᵢ)`. -/
theorem f_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    f D q i • m ∈ weightSpace D q M (lam - D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_f, smul_assoc, mul_smul, hm y, smul_comm (f D q i), smul_smul]
  simp [zpow_sub₀ hq, div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
/-- For a generic parameter `q`, distinct weights give distinct characters `y ↦ q^⟨λ, y⟩` of `Y`,
since the pairing is perfect. -/
theorem injective_zpow_pairing (hq : IsGenericQuantumParameter q) :
    Function.Injective fun (lam : X) (y : Y) => q ^ D.pairing lam y := by
  intro a b hab
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y => ?_)
  exact hq.zpow_injective (congrFun hab y)

/-- For a generic parameter `q`, the type-1 weight spaces are independent: the sum
`⨆ λ, M_λ` is direct. -/
theorem iSupIndep_weightSpace (hq : IsGenericQuantumParameter q) :
    iSupIndep (weightSpace D q M) := by
  let g : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have hcomm (y z : Y) : Commute (g y) (g z) := LinearMap.ext fun m => by
    simp [g, ← mul_smul, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo g
    fun y z φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) φ
  refine (hind.comp (injective_zpow_pairing (D := D) hq)).mono fun lam m hm => ?_
  simp only [Function.comp_apply, Submodule.mem_iInf]
  exact fun y => Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (hm y))

/-- Weights with the same character `y ↦ q^⟨λ, y⟩` have the same weight space. -/
theorem weightSpace_eq_of_zpow_pairing_eq {lam mu : X}
    (h : (fun y => q ^ D.pairing lam y) = fun y => q ^ D.pairing mu y) :
    weightSpace D q M lam = weightSpace D q M mu := by
  ext m
  exact forall_congr' fun y => by rw [congrFun h y]

open scoped Classical in
/-- The part of a finite sum of weight vectors whose weights have the character of `μ` is the
image of the sum under an element of `U`. For generic `q`, distinct weights have distinct characters
(`injective_zpow_pairing`), so this part is the single component of weight `μ`. -/
theorem exists_smul_eq_sum_of_mem_weightSpace {s : Finset X} {m : X → M}
    (hm : ∀ lam ∈ s, m lam ∈ weightSpace D q M lam) (mu : X) :
    ∃ u : QuantizedEnvelopingAlgebra D q, u • ∑ lam ∈ s, m lam =
      ∑ lam ∈ s with (fun y => q ^ D.pairing lam y) = (fun y => q ^ D.pairing mu y), m lam := by
  have hsep (lam : X) (h : (fun y => q ^ D.pairing lam y) ≠ fun y => q ^ D.pairing mu y) :
      ∃ y, q ^ D.pairing mu y ≠ q ^ D.pairing lam y := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp h
    exact ⟨y, Ne.symm hy⟩
  choose! y hy using hsep
  -- `v lam` acts on `M_ν` by the scalar `sc ν lam`: `1` when `ν` has the character of `mu`, and
  -- `0` at `ν = lam`.
  let sc (nu lam : X) : K := (q ^ D.pairing mu (y lam) - q ^ D.pairing lam (y lam))⁻¹ *
    (q ^ D.pairing nu (y lam) - q ^ D.pairing lam (y lam))
  let v (lam : X) : QuantizedEnvelopingAlgebra D q :=
    (q ^ D.pairing mu (y lam) - q ^ D.pairing lam (y lam))⁻¹ •
      (k D q (y lam) - algebraMap K _ (q ^ D.pairing lam (y lam)))
  have hv (lam nu : X) {x : M} (hx : x ∈ weightSpace D q M nu) : v lam • x = sc nu lam • x := by
    rw [smul_assoc, sub_smul, algebraMap_smul, hx, ← sub_smul, smul_smul]
  have hprod (l : List X) (nu : X) {x : M} (hx : x ∈ weightSpace D q M nu) :
      (l.map v).prod • x = (l.map (sc nu)).prod • x := by
    induction l with
    | nil => simp
    | cons lam l ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, smul_comm, hv lam nu hx,
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  let l := (s.filter fun lam => (fun y => q ^ D.pairing lam y) ≠ fun y => q ^ D.pairing mu y).toList
  refine ⟨(l.map v).prod, ?_⟩
  rw [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun nu hnu => ?_
  rw [hprod _ nu (hm nu hnu)]
  split_ifs with h
  · rw [List.prod_eq_one, one_smul]
    simp only [l, List.mem_map, Finset.mem_toList, Finset.mem_filter]
    rintro _ ⟨lam, ⟨-, hlam⟩, rfl⟩
    simp only [sc, congrFun h]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hy lam hlam))
  · rw [List.prod_eq_zero, zero_smul]
    exact List.mem_map.mpr ⟨nu, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hnu, h⟩),
      by simp [sc]⟩

/-! ### Closure properties -/

section Closure

variable {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- A `U`-linear map sends `M_λ` into `N_λ`. -/
theorem map_mem_weightSpace (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : g m ∈ weightSpace D q N lam := fun y => by
  rw [← map_smul, hm y, g.map_smul_of_tower]

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- If every word of length `l` in the `Eᵢ` kills `m`, so does every longer word. -/
theorem list_prod_map_e_smul_eq_zero_of_le {m : M} {l : ℕ}
    (h : ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) {w : List ι}
    (hw : l ≤ w.length) : (w.map (e D q)).prod • m = 0 := by
  rw [← List.take_append_drop (w.length - l) w, List.map_append, List.prod_append, mul_smul,
    h _ (by simp; omega), smul_zero]

variable {α : Type*} {P : α → Type*} [∀ a, AddCommGroup (P a)] [∀ a, Module K (P a)]
  [∀ a, Module (QuantizedEnvelopingAlgebra D q) (P a)]
  [∀ a, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (P a)]
  (g : ∀ a, P a →ₗ[QuantizedEnvelopingAlgebra D q] M)

/-- A module spanned by the images of `U`-linear maps out of type-1 weight modules is a type-1
weight module. -/
theorem IsTypeOneWeightModule.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q M := by
  refine Submodule.eq_top_iff'.mpr fun m => ?_
  induction m using iSup_range_induction g hg with
  | image a x =>
    induction x using iSup_range_induction (fun lam => (weightSpace D q (P a) lam).subtype)
      (by simpa only [Submodule.range_subtype] using isTypeOneWeightModule_iff.mp (hP a)) with
    | image lam x => exact Submodule.mem_iSup_of_mem lam (map_mem_weightSpace (g a) x.property)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

/-- A module spanned by the images of `U`-linear maps out of integrable modules is integrable. -/
theorem IsIntegrable.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsIntegrable D q (P a)) : IsIntegrable D q M :=
  .mk (.of_iSup_range g hg fun a => (hP a).isTypeOneWeightModule)
    (fun i => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_e_smul_eq_zero i)
    (fun i => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_f_smul_eq_zero i)

/-- A module spanned by the images of `U`-linear maps out of modules in `O_int` lies in
`O_int`. -/
theorem InOint.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, InOint D q (P a)) : InOint D q M := by
  refine .mk (.of_iSup_range g hg fun a => (hP a).isIntegrable) fun m => ?_
  suffices ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map (e D q)).prod • m = 0 from
    this.imp fun l h w hw => h w hw.ge
  induction m using iSup_range_induction g hg with
  | image a x =>
    obtain ⟨l, hl⟩ := (hP a).exists_list_prod_e_smul_eq_zero x
    exact ⟨l, fun w hw => by rw [← map_smul, list_prod_map_e_smul_eq_zero_of_le hl hw, map_zero]⟩
  | zero => exact ⟨0, fun w _ => smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨l', hl'⟩ := hy
    exact ⟨l + l', fun w hw => by rw [smul_add, hl w (by omega), hl' w (by omega), add_zero]⟩

/-! #### Quotients, direct sums and submodules -/

/-- The target of a surjective `U`-linear map out of a type-1 weight module (a quotient) is a
type-1 weight module. -/
theorem IsTypeOneWeightModule.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsTypeOneWeightModule D q N) :
    IsTypeOneWeightModule D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective `U`-linear map out of an integrable module is integrable. -/
theorem IsIntegrable.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsIntegrable D q N) : IsIntegrable D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective `U`-linear map out of a module in `O_int` lies in `O_int`. -/
theorem InOint.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : InOint D q N) : InOint D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- A direct sum of type-1 weight modules is a type-1 weight module. -/
theorem IsTypeOneWeightModule.directSum
    (h : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A direct sum of integrable modules is integrable. -/
theorem IsIntegrable.directSum (h : ∀ a, IsIntegrable D q (P a)) :
    IsIntegrable D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A direct sum of modules in `O_int` lies in `O_int`. -/
theorem InOint.directSum (h : ∀ a, InOint D q (P a)) :
    InOint D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A `U`-submodule of a type-1 weight module is a type-1 weight module: the parts of a vector of
the submodule along the characters `y ↦ q^⟨λ, y⟩` are images of it under elements of `U`. -/
theorem IsTypeOneWeightModule.submodule (h : IsTypeOneWeightModule D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsTypeOneWeightModule D q S := by
  classical
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (x : M)).mp
    (by rw [h]; trivial)
  rw [Finsupp.sum] at hsum
  let χ (lam : X) : Y → K := fun y => q ^ D.pairing lam y
  -- the part of `x` along the character `τ`
  let part (τ : Y → K) : M := ∑ lam ∈ c.support with χ lam = τ, c lam
  have hpart (lam : X) : part (χ lam) ∈ S := by
    obtain ⟨u, hu⟩ := exists_smul_eq_sum_of_mem_weightSpace (fun lam _ => hc lam) lam
    rw [hsum] at hu
    simp only [part, χ]
    rw [← hu]
    exact S.smul_mem u x.property
  have hpart' (lam : X) : part (χ lam) ∈ weightSpace D q M lam :=
    Submodule.sum_mem _ fun nu hnu => by
      rw [← weightSpace_eq_of_zpow_pairing_eq (M := M) (Finset.mem_filter.mp hnu).2]
      exact hc nu
  have hS (τ : Y → K) : part τ ∈ S := by
    by_cases hτ : ∃ lam, χ lam = τ
    · obtain ⟨lam, rfl⟩ := hτ
      exact hpart lam
    · rw [show part τ = 0 from Finset.sum_eq_zero fun lam hlam =>
        absurd ⟨lam, (Finset.mem_filter.mp hlam).2⟩ hτ]
      exact zero_mem S
  have hx : x = ∑ τ ∈ c.support.image χ, (⟨part τ, hS τ⟩ : S) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum, ← hsum, ← Finset.sum_fiberwise_of_maps_to (t := c.support.image χ)
      (g := χ) fun _ h => Finset.mem_image_of_mem _ h]
  rw [hx]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  obtain ⟨lam, -, rfl⟩ := Finset.mem_image.mp hτ
  exact Submodule.mem_iSup_of_mem lam fun y => Subtype.ext (hpart' lam y)

/-- A `U`-submodule of an integrable module is integrable. -/
theorem IsIntegrable.submodule (h : IsIntegrable D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsIntegrable D q S := by
  refine .mk (h.isTypeOneWeightModule.submodule S) (fun i x => ?_) fun i x => ?_
  · obtain ⟨n, hn⟩ := h.exists_pow_e_smul_eq_zero i x
    exact ⟨n, Subtype.ext hn⟩
  · obtain ⟨n, hn⟩ := h.exists_pow_f_smul_eq_zero i x
    exact ⟨n, Subtype.ext hn⟩

/-- A `U`-submodule of a module in `O_int` lies in `O_int`. -/
theorem InOint.submodule (h : InOint D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : InOint D q S := by
  refine .mk (h.isIntegrable.submodule S) fun x => ?_
  obtain ⟨l, hl⟩ := h.exists_list_prod_e_smul_eq_zero x
  exact ⟨l, fun w hw => Subtype.ext (hl w hw)⟩

end Closure

end TauCeti.QuantizedEnvelopingAlgebra
