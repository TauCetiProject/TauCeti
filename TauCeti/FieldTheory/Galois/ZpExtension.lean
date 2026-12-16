/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Relrank
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# `ℤ_p`-extensions and their layers

A **`ℤ_p`-extension** of a field `K` is a Galois extension `L / K` whose Galois group `Γ` is
isomorphic, as a topological group, to the additive group of the `p`-adic integers
(`TauCeti.ZpExtension`). Here the isomorphism `Γ ≃ₜ* Multiplicative ℤ_[p]` is part of the data.
The open subgroups of `ℤ_p` are the subgroups `pⁿ ℤ_p`, so the closed subgroups
`Γₙ = Γ ^ (pⁿ)` of finite index (`TauCeti.ZpExtension.layerSubgroup`) form a decreasing chain with
trivial intersection. Their fixed fields are the **layers**
`K = K₀ ⊂ K₁ ⊂ K₂ ⊂ ⋯ ⊂ L` (`TauCeti.ZpExtension.layer`), the finite Galois subextensions
of the tower along which Iwasawa theory follows class groups and units.

The subgroup `Γₙ` consists of the `pⁿ`-th powers in `Γ`
(`TauCeti.ZpExtension.mem_layerSubgroup_iff_exists_pow_eq`), so it does not depend on the chosen
isomorphism, and neither do the layers (`TauCeti.ZpExtension.layer_eq`). If `γ ∈ Γ` corresponds to
`1 ∈ ℤ_p`, so that it is a topological generator, then `Kₙ` is the field fixed by the single
automorphism `γ ^ (pⁿ)` (`TauCeti.ZpExtension.mem_layer_iff_apply_eq`).

The layer `Kₙ` has degree `pⁿ` over `K` and is Galois over it, the layers increase strictly,
and their union is `L`. Reduction modulo `pⁿ` identifies `Gal(Kₙ / K)` with `ℤ / pⁿ ℤ`
(`TauCeti.ZpExtension.layerGaloisEquiv`): the class of the restriction of `σ ∈ Γ` is the
reduction of the `p`-adic integer corresponding to `σ`. These identifications for different `n`
are compatible with restriction of automorphisms and reduction `ℤ / pᵐ ℤ → ℤ / pⁿ ℤ`.

Every proper intermediate field is finite over `K` and is a unique layer. Its degree
determines its layer index, and `[Kₘ : Kₙ] = p^(m - n)` for `n ≤ m`. The ambient extension
and every layer are abelian Galois over `K`. The prime `p` is determined by the extension.

A finite extension `M` of `K` inside `L` is again the base of a `ℤ_p`-extension `L / M`
(`TauCeti.ZpExtension.towerTopOfFinite`): its coordinate is the coordinate of the restriction of
an automorphism to `L / K`, divided by `pⁿ` where `pⁿ = [M : K]`. The inclusion of Galois groups
multiplies that coordinate by `pⁿ` (`TauCeti.ZpExtension.toAdd_galEquiv_towerTopOfFinite`), and
the layers of `L / M`, viewed over `K`, are the original layers shifted by `n`
(`TauCeti.ZpExtension.restrictScalars_layer_towerTopOfFinite`).

For `n ≤ m` the layer `Kₘ` is an algebra over `Kₙ` through the inclusion
(`TauCeti.ZpExtension.layerAlgebra`). Along it `Kₘ / Kₙ` is Galois of degree `p ^ (m - n)`, and
three layers form a scalar tower. This is the form in which the norms and extensions between the
arithmetic of the layers are stated.

## Main definitions

* `TauCeti.ZpExtension p K L`: a Galois extension `L / K` with a topological group isomorphism
  `Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]`.
* `TauCeti.ZpExtension.layerSubgroup E n`: the open normal subgroup `Γ ^ (pⁿ)` of `Gal(L/K)`.
* `TauCeti.ZpExtension.layer E n`: the `n`-th layer `Kₙ`, the fixed field of `Γ ^ (pⁿ)`.
* `TauCeti.ZpExtension.layerGaloisEquiv E n`: the isomorphism `Gal(Kₙ/K) ≃* ℤ / pⁿ ℤ`.
* `TauCeti.ZpExtension.layerAlgebra E h`: the algebra `Kₘ` over `Kₙ` for `h : n ≤ m`.
* `TauCeti.ZpExtension.towerIndex E M`: the layer index of a finite intermediate field `M`.
* `TauCeti.ZpExtension.towerTopOfFinite E M`: the `ℤ_p`-extension `L / M` for a finite extension
  `M / K` inside `L`.

## Main results

* `TauCeti.ZpExtension.layer_zero`, `TauCeti.ZpExtension.layer_strictMono`,
  `TauCeti.ZpExtension.finrank_layer`, `TauCeti.ZpExtension.iSup_layer`: `K₀ = K`, the layers
  increase strictly, `[Kₙ : K] = pⁿ`, and the union of the layers is `L`.
* `TauCeti.ZpExtension.fixingSubgroup_layer`: the Galois group of `L / Kₙ` is `Γ ^ (pⁿ)`.
* `TauCeti.ZpExtension.layer_eq`: the layers do not depend on the isomorphism with `ℤ_p`.
* `TauCeti.ZpExtension.existsUnique_layer_eq`,
  `TauCeti.ZpExtension.layer_eq_iff_finrank_eq`: finite intermediate fields are unique layers,
  characterized by degree.
* `TauCeti.ZpExtension.finiteDimensional_iff_ne_top`: an intermediate field is finite exactly
  when it is proper.
* `TauCeti.ZpExtension.relfinrank_layer`: the relative degrees between layers.
* `TauCeti.ZpExtension.prime_eq`: the prime of a `ℤ_p`-extension is unique.
* `TauCeti.ZpExtension.mem_layer_iff_apply_eq`: `Kₙ` is the field fixed by `γ ^ (pⁿ)`.
* `TauCeti.ZpExtension.layerGaloisEquiv_restrictNormal`,
  `TauCeti.ZpExtension.castHom_layerGaloisEquiv_restrictNormal`: the identification of
  `Gal(Kₙ/K)` with `ℤ / pⁿ ℤ` on restrictions, and its compatibility between layers.
* `TauCeti.ZpExtension.finrank_layerAlgebra`, `TauCeti.ZpExtension.isGalois_layerAlgebra`:
  `Kₘ / Kₙ` is Galois of degree `p ^ (m - n)`.
* `TauCeti.ZpExtension.restrictNormal_pow_mul_pow_apply`,
  `TauCeti.ZpExtension.injOn_restrictNormal_pow_mul_pow`: the restrictions to `Kₘ` of the
  `γ ^ (i pⁿ)` fix `Kₙ`, and for a topological generator `γ` they are pairwise distinct for
  `i < p ^ (m - n)`.
* `TauCeti.ZpExtension.toAdd_galEquiv_towerTopOfFinite`,
  `TauCeti.ZpExtension.toAdd_galEquiv_symm_towerTopOfFinite`: the coordinate inclusion diagram
  between the tower over a finite intermediate field and the original tower.
* `TauCeti.ZpExtension.restrictScalars_layer_towerTopOfFinite`: the layers of the tower over a
  finite intermediate field are the shifted layers of the original tower.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Definition 3.1.1 and Definition 3.2.3.
* L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §13.1.

## Provenance

The construction of the tower over a finite intermediate field
(`TauCeti.ZpExtension.towerTopOfFinite`) follows the corresponding construction in the
supplementary implementation [acmepjz/lean-iwasawa](https://github.com/acmepjz/lean-iwasawa),
which was consulted as an implementation guide; no code is copied from it.
-/

public section

open IntermediateField

namespace TauCeti

/-- A **`ℤ_p`-extension** of `K`: a Galois extension `L / K` together with a topological group
isomorphism between its Galois group and the additive group of the `p`-adic integers, written
multiplicatively. -/
@[ext]
structure ZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] where
  /-- The extension `L / K` is Galois. -/
  isGalois : IsGalois K L
  /-- The identification of the Galois group of `L / K` with the additive group of `ℤ_[p]`. -/
  galEquiv : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

include E in
/-- A `ℤ_p`-extension is abelian Galois over its base. -/
theorem isAbelianGalois : IsAbelianGalois K L :=
  have := E.isGalois
  { is_comm.comm σ τ := E.galEquiv.injective (by simp [mul_comm]) }

/-! ### The subgroups `Γ ^ (pⁿ)` -/

/-- The open normal subgroup `Γₙ = Γ ^ (pⁿ)` of the Galois group `Γ` of a `ℤ_p`-extension: the
preimage of `pⁿ ℤ_p` under the identification of `Γ` with `ℤ_p`. -/
noncomputable def layerSubgroup (n : ℕ) : OpenNormalSubgroup Gal(L/K) :=
  (padicIntLevel p n).comap E.galEquiv.toMonoidHom (by exact E.galEquiv.continuous)

/-- The underlying subgroup of `Γ ^ (pⁿ)` is the preimage of `pⁿ ℤ_p`. -/
theorem layerSubgroup_toSubgroup (n : ℕ) :
    (E.layerSubgroup n).toSubgroup =
      (padicIntLevel p n).toSubgroup.comap E.galEquiv.toMonoidHom := by
  rw [layerSubgroup]
  exact OpenNormalSubgroup.toSubgroup_comap _ _ _

/-- An automorphism lies in `Γ ^ (pⁿ)` exactly when the corresponding `p`-adic integer is
divisible by `pⁿ`. -/
theorem mem_layerSubgroup_iff {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd :=
  OpenNormalSubgroup.mem_comap.trans (mem_padicIntLevel_iff p n)

/-- **`Γ ^ (pⁿ)` consists of the `pⁿ`-th powers.** An automorphism lies in `Γ ^ (pⁿ)` exactly
when it is a `pⁿ`-th power in the Galois group. -/
theorem mem_layerSubgroup_iff_exists_pow_eq {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ ∃ τ : Gal(L/K), τ ^ p ^ n = σ := by
  rw [mem_layerSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨E.galEquiv.symm (Multiplicative.ofAdd z), E.galEquiv.injective ?_⟩
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    simp [hz]
  · rintro ⟨τ, rfl⟩
    exact ⟨(E.galEquiv τ).toAdd, by simp⟩

/-- The subgroups `Γ ^ (pⁿ)` do not depend on the identification of the Galois group with
`ℤ_p`. -/
theorem layerSubgroup_eq (E' : ZpExtension p K L) (n : ℕ) :
    E.layerSubgroup n = E'.layerSubgroup n :=
  SetLike.ext fun _ ↦ by
    rw [mem_layerSubgroup_iff_exists_pow_eq, mem_layerSubgroup_iff_exists_pow_eq]

/-- `Γ ^ (p⁰)` is the whole Galois group. -/
@[simp]
theorem layerSubgroup_zero : (E.layerSubgroup 0).toSubgroup = ⊤ :=
  eq_top_iff.mpr fun σ _ ↦ E.mem_layerSubgroup_iff.mpr (by simp)

/-- The subgroups `Γ ^ (pⁿ)` decrease. -/
theorem layerSubgroup_antitone : Antitone E.layerSubgroup := fun _ _ hmn _ hσ ↦
  E.mem_layerSubgroup_iff.mpr ((pow_dvd_pow _ hmn).trans (E.mem_layerSubgroup_iff.mp hσ))

/-- `Γ ^ (pⁿ)` has index `pⁿ` in the Galois group. -/
@[simp]
theorem index_layerSubgroup (n : ℕ) : (E.layerSubgroup n).toSubgroup.index = p ^ n := by
  rw [layerSubgroup_toSubgroup, Subgroup.index_comap_of_surjective _ E.galEquiv.surjective,
    index_padicIntLevel]

/-- The subgroups `Γ ^ (pⁿ)` intersect trivially: a nonzero `p`-adic integer is not divisible by
every power of `p`. -/
theorem iInf_layerSubgroup : ⨅ n, (E.layerSubgroup n).toSubgroup = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  have hdvd (n : ℕ) : (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd :=
    E.mem_layerSubgroup_iff.mp (Subgroup.mem_iInf.mp hσ n)
  have h0 : (E.galEquiv σ).toAdd = 0 := by
    by_contra hne
    have := (PadicInt.mem_span_pow_iff_le_valuation _ hne _).mp
      (Ideal.mem_span_singleton.mpr (hdvd ((E.galEquiv σ).toAdd.valuation + 1)))
    omega
  rw [Subgroup.mem_bot, ← map_eq_one_iff E.galEquiv E.galEquiv.injective]
  exact Multiplicative.toAdd.injective h0

/-! ### The layers -/

/-- The `n`-th **layer** `Kₙ` of a `ℤ_p`-extension: the field fixed by `Γ ^ (pⁿ)`. It has degree
`pⁿ` over `K` (`finrank_layer`) and does not depend on the identification of the Galois group
with `ℤ_p` (`layer_eq`). -/
noncomputable def layer (n : ℕ) : IntermediateField K L :=
  fixedField (E.layerSubgroup n).toSubgroup

/-- An element lies in the `n`-th layer exactly when it is fixed by every automorphism whose
`p`-adic integer is divisible by `pⁿ`. -/
theorem mem_layer_iff {n : ℕ} {x : L} :
    x ∈ E.layer n ↔ ∀ σ : Gal(L/K), (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd → σ x = x := by
  simp only [layer, mem_fixedField_iff]
  exact forall_congr' fun σ ↦ imp_congr_left E.mem_layerSubgroup_iff

/-- The layers of a `ℤ_p`-extension do not depend on the identification of the Galois group with
`ℤ_p`. -/
theorem layer_eq (E' : ZpExtension p K L) : E.layer = E'.layer :=
  funext fun n ↦ by rw [layer, layer, layerSubgroup_eq E E']

/-- **The Galois group of `L` over the `n`-th layer is `Γ ^ (pⁿ)`.** -/
theorem fixingSubgroup_layer (n : ℕ) :
    (E.layer n).fixingSubgroup = (E.layerSubgroup n).toSubgroup :=
  have := E.isGalois
  fixingSubgroup_fixedField_of_isOpen (E.layerSubgroup n).isOpen

/-- The zeroth layer is the base field. -/
@[simp]
theorem layer_zero : E.layer 0 = ⊥ := by
  have := E.isGalois
  rw [layer, layerSubgroup_zero, InfiniteGalois.fixedField_bot]

/-- The layers increase. -/
theorem layer_mono : Monotone E.layer := fun _ _ hmn ↦
  fixedField_antitone (E.layerSubgroup_antitone hmn)

/-- Each layer is finite over the base field. -/
instance finiteDimensional_layer (n : ℕ) : FiniteDimensional K (E.layer n) :=
  have := E.isGalois
  finiteDimensional_fixedField_of_isOpen (E.layerSubgroup n).isOpen

/-- **The `n`-th layer has degree `pⁿ`** over the base field. -/
@[simp]
theorem finrank_layer (n : ℕ) : Module.finrank K (E.layer n) = p ^ n := by
  have := E.isGalois
  rw [layer, finrank_fixedField_of_isOpen (E.layerSubgroup n).isOpen, index_layerSubgroup]

/-- The layers increase strictly. -/
theorem layer_strictMono : StrictMono E.layer :=
  E.layer_mono.strictMono_of_injective fun m n h ↦
    Nat.pow_right_injective (Fact.out : p.Prime).two_le <| by
      simpa only [finrank_layer] using
        congrArg (fun F : IntermediateField K L ↦ Module.finrank K F) h

/-- Each layer is Galois over the base field: its Galois group over it is the quotient of the
abelian group `Γ` by `Γ ^ (pⁿ)`. -/
instance isGalois_layer (n : ℕ) : IsGalois K (E.layer n) := by
  have := E.isGalois
  refine ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (E.layer n)).mp ?_).2
  rw [fixingSubgroup_layer]
  exact ⟨(E.layerSubgroup n).isOpen, inferInstance⟩

/-- Each layer is abelian Galois over the base field. -/
instance isAbelianGalois_layer (n : ℕ) : IsAbelianGalois K (E.layer n) :=
  have := E.isAbelianGalois
  { E.isGalois_layer n, (inferInstance : IsMulCommutative Gal(E.layer n/K)) with }

/-- The relative degree between two layers is the corresponding power of `p`. For `m ≤ n`,
Mathlib's relative degree over the intersection is `1`. -/
@[simp]
theorem relfinrank_layer (n m : ℕ) :
    (E.layer n).relfinrank (E.layer m) = p ^ (m - n) := by
  by_cases h : n ≤ m
  · have hdeg := finrank_bot_mul_relfinrank (E.layer_mono h)
    rw [finrank_layer, finrank_layer] at hdeg
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n)
    rw [hdeg, ← pow_add, Nat.add_sub_of_le h]
  · rw [relfinrank_eq_one_of_le (E.layer_mono (le_of_not_ge h)),
      Nat.sub_eq_zero_of_le (le_of_not_ge h), pow_zero]

/-- **The union of the layers is the whole `ℤ_p`-extension.** -/
theorem iSup_layer : ⨆ n, E.layer n = ⊤ := by
  have := E.isGalois
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, E.layer n), fixingSubgroup_iSup]
  simp only [fixingSubgroup_layer, iInf_layerSubgroup, fixedField_bot]

/-! ### Classification of intermediate fields -/

/-- Every proper intermediate field of a `ℤ_p`-extension is a layer. -/
theorem exists_layer_eq_of_ne_top (F : IntermediateField K L) (hF : F ≠ ⊤) :
    ∃ n : ℕ, E.layer n = F := by
  have := E.isGalois
  let H := F.fixingSubgroup.comap E.galEquiv.symm.toMonoidHom
  have hclosed : IsClosed (H : Set (Multiplicative ℤ_[p])) :=
    (InfiniteGalois.fixingSubgroup_isClosed F).preimage E.galEquiv.symm.continuous
  have hne : H ≠ ⊥ := by
    intro hbot
    have hfix' : F.fixingSubgroup = ⊥ := by
      ext σ
      simpa [H] using SetLike.ext_iff.mp hbot (E.galEquiv σ)
    apply hF
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, hfix', fixedField_bot]
  obtain ⟨n, hn⟩ := H.exists_eq_padicIntLevel_of_isClosed hclosed hne
  refine ⟨n, ?_⟩
  have hfix' : F.fixingSubgroup = (E.layerSubgroup n).toSubgroup := by
    ext σ
    simpa [H, E.layerSubgroup_toSubgroup] using SetLike.ext_iff.mp hn (E.galEquiv σ)
  rw [layer, ← hfix', InfiniteGalois.fixedField_fixingSubgroup]

include E in
/-- Every proper intermediate field is finite over the base. -/
theorem finiteDimensional_of_ne_top (F : IntermediateField K L) (hF : F ≠ ⊤) :
    FiniteDimensional K F := by
  obtain ⟨n, rfl⟩ := E.exists_layer_eq_of_ne_top F hF
  infer_instance

include E in
/-- The ambient field of a `ℤ_p`-extension is infinite-dimensional over the base. -/
theorem not_finiteDimensional : ¬ FiniteDimensional K L := by
  intro h
  have : Finite (Multiplicative ℤ_[p]) :=
    Finite.of_surjective E.galEquiv E.galEquiv.surjective
  have : Finite ℤ_[p] := Finite.of_surjective _ Multiplicative.toAdd.surjective
  have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  exact not_finite ℕ

include E in
/-- An intermediate field is finite precisely when it is proper. -/
theorem finiteDimensional_iff_ne_top (F : IntermediateField K L) :
    FiniteDimensional K F ↔ F ≠ ⊤ := by
  refine ⟨fun h htop ↦ ?_, E.finiteDimensional_of_ne_top F⟩
  subst F
  have := h
  exact E.not_finiteDimensional
    (topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).toLinearEquiv.finiteDimensional

/-- Every finite intermediate field is a unique layer. -/
theorem existsUnique_layer_eq (F : IntermediateField K L) [FiniteDimensional K F] :
    ∃! n : ℕ, E.layer n = F := by
  obtain ⟨n, hn⟩ := E.exists_layer_eq_of_ne_top F
    ((E.finiteDimensional_iff_ne_top F).mp inferInstance)
  exact ⟨n, hn, fun m hm ↦ E.layer_strictMono.injective (hm.trans hn.symm)⟩

/-- The finite intermediate fields are exactly the layers. -/
theorem finiteDimensional_iff_exists_layer_eq (F : IntermediateField K L) :
    FiniteDimensional K F ↔ ∃ n : ℕ, E.layer n = F := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := h
    exact (E.existsUnique_layer_eq F).exists
  · rintro ⟨n, rfl⟩
    infer_instance

/-- An intermediate field is the `n`-th layer exactly when it has degree `pⁿ`. -/
theorem layer_eq_iff_finrank_eq (F : IntermediateField K L)
    (n : ℕ) : E.layer n = F ↔ Module.finrank K F = p ^ n := by
  refine ⟨fun h ↦ h ▸ E.finrank_layer n, fun h ↦ ?_⟩
  have : FiniteDimensional K F := Module.finite_of_finrank_pos
    (by rw [h]; exact pow_pos (Fact.out : p.Prime).pos n)
  obtain ⟨m, rfl, -⟩ := E.existsUnique_layer_eq F
  rw [finrank_layer] at h
  exact congrArg E.layer (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

/-- The layer index is determined by the intermediate field. -/
@[simp]
theorem layer_eq_layer_iff {n m : ℕ} : E.layer n = E.layer m ↔ n = m :=
  E.layer_strictMono.injective.eq_iff

/-- Layer inclusion is equivalent to comparison of the indices. -/
@[simp]
theorem layer_le_layer_iff {n m : ℕ} : E.layer n ≤ E.layer m ↔ n ≤ m :=
  E.layer_strictMono.le_iff_le

include E in
/-- The prime of a `ℤ_p`-extension is determined by the underlying field extension. -/
theorem prime_eq {q : ℕ} [Fact q.Prime] (E' : ZpExtension q K L) : p = q := by
  obtain ⟨n, hn, -⟩ := E'.existsUnique_layer_eq (E.layer 1)
  have hdegree : q ^ n = p := by
    rw [← E'.finrank_layer, hn, E.finrank_layer, pow_one]
  exact ((Fact.out : p.Prime).pow_eq_iff.mp hdegree).1.symm

/-- **The `n`-th layer is the field fixed by `γ ^ (pⁿ)`**, where the automorphism
`γ = galEquiv⁻¹ 1` corresponds to the topological generator `1` of `ℤ_p`. -/
theorem mem_layer_iff_apply_eq {n : ℕ} {x : L} :
    x ∈ E.layer n ↔ E.galEquiv.symm (Multiplicative.ofAdd ((p : ℤ_[p]) ^ n)) x = x := by
  have := E.isGalois
  refine ⟨fun hx ↦ E.mem_layer_iff.mp hx _ (by simp), fun hx ↦ E.mem_layer_iff.mpr ?_⟩
  -- The stabilizer of `x` is open; pull it back to an open subgroup `U` of `ℤ_p`.
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hopen : IsOpen (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)) := by
    have := adjoin.finiteDimensional hint
    simpa using fixingSubgroup_isOpen K⟮x⟯
  let U : OpenSubgroup (Multiplicative ℤ_[p]) :=
    OpenSubgroup.comap E.galEquiv.symm.toMonoidHom (by exact E.galEquiv.symm.continuous)
      ⟨MulAction.stabilizer Gal(L/K) x, hopen⟩
  -- Membership in a preimage and in a stabilizer unfold to this by definition.
  have hU {y : Multiplicative ℤ_[p]} : y ∈ U ↔ E.galEquiv.symm y x = x := Iff.rfl
  -- `U` contains some `pᵐ ℤ_p` and `pⁿ`, hence all of `pⁿ ℤ_p = pⁿ ℤ + pⁿ⁺ᵐ ℤ_p`.
  obtain ⟨m, hm⟩ := exists_padicIntLevel_le p U
  intro σ ⟨z, hz⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m z)
  have hσ : E.galEquiv σ = Multiplicative.ofAdd ((p : ℤ_[p]) ^ n) ^ z.appr m *
      Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * ((p : ℤ_[p]) ^ n * w)) := by
    apply Multiplicative.toAdd.injective
    rw [hz, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]
    linear_combination (p : ℤ_[p]) ^ n * hw
  have hmem : E.galEquiv σ ∈ U :=
    hσ ▸ U.mul_mem (U.pow_mem (hU.mpr hx) _) (hm ((mem_padicIntLevel_iff p m).mpr (by simp)))
  simpa using hU.mp hmem

/-! ### The Galois groups of the layers -/

/-- The reduction modulo `pⁿ` of the `p`-adic integer of an automorphism of a `ℤ_p`-extension, as a
homomorphism to `ℤ / pⁿ ℤ` written multiplicatively. Its kernel is `Γ ^ (pⁿ)`. -/
private noncomputable def toZModPowHom (n : ℕ) : Gal(L/K) →* Multiplicative (ZMod (p ^ n)) :=
  ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative).comp E.galEquiv.toMonoidHom

private theorem surjective_toZModPowHom (n : ℕ) : Function.Surjective (E.toZModPowHom n) :=
  (surjective_toMultiplicative_toZModPow p n).comp E.galEquiv.surjective

private theorem layerSubgroup_eq_ker_toZModPowHom (n : ℕ) :
    (E.layerSubgroup n).toSubgroup = (E.toZModPowHom n).ker := by
  rw [toZModPowHom, ← MonoidHom.comap_ker, ← padicIntLevel_toSubgroup, layerSubgroup_toSubgroup]

/-- The isomorphism `Gal(Kₙ / K) ≃* ℤ / pⁿ ℤ` of the Galois group of the `n`-th layer with the
integers modulo `pⁿ`, written multiplicatively: the restriction of `σ ∈ Γ` to `Kₙ` corresponds to
the reduction modulo `pⁿ` of the `p`-adic integer of `σ` (`layerGaloisEquiv_restrictNormal`). -/
noncomputable def layerGaloisEquiv (n : ℕ) :
    Gal(E.layer n/K) ≃* Multiplicative (ZMod (p ^ n)) :=
  letI := E.isGalois
  (InfiniteGalois.normalAutEquivQuotient
      ⟨(E.layerSubgroup n).toSubgroup, (E.layerSubgroup n).toOpenSubgroup.isClosed⟩).symm.trans <|
    QuotientGroup.liftEquiv _ (E.surjective_toZModPowHom n) (E.layerSubgroup_eq_ker_toZModPowHom n)

/-- **The Galois group of the `n`-th layer is `ℤ / pⁿ ℤ`**: the restriction of `σ ∈ Gal(L/K)` to
the `n`-th layer corresponds to the reduction modulo `pⁿ` of the `p`-adic integer of `σ`. -/
@[simp]
theorem layerGaloisEquiv_restrictNormal (n : ℕ) (σ : Gal(L/K)) :
    E.layerGaloisEquiv n (σ.restrictNormal (E.layer n)) =
      Multiplicative.ofAdd (PadicInt.toZModPow n (E.galEquiv σ).toAdd) := by
  have := E.isGalois
  -- `InfiniteGalois.normalAutEquivQuotient` sends the class of `σ` to `σ.restrictNormal _`.
  have h := InfiniteGalois.normalAutEquivQuotient_apply
    ⟨(E.layerSubgroup n).toSubgroup, (E.layerSubgroup n).toOpenSubgroup.isClosed⟩ σ
  refine (MulEquiv.trans_apply _ _ _).trans <|
    (congrArg (QuotientGroup.liftEquiv _ _ _) ((MulEquiv.symm_apply_eq _).mpr h.symm)).trans ?_
  rw [QuotientGroup.liftEquiv_mk]
  simp [toZModPowHom]

/-- The Galois group of each layer over the base field is cyclic. -/
instance isCyclic_layer (n : ℕ) : IsCyclic Gal(E.layer n/K) :=
  (E.layerGaloisEquiv n).isCyclic.mpr inferInstance

/-- **The identifications of the Galois groups of the layers are compatible with restriction**:
for `m ≤ n`, reducing modulo `pᵐ` the class in `ℤ / pⁿ ℤ` of the restriction of `σ` to the `n`-th
layer gives the class of its restriction to the `m`-th layer. -/
theorem castHom_layerGaloisEquiv_restrictNormal {m n : ℕ} (hmn : m ≤ n) (σ : Gal(L/K)) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (E.layerGaloisEquiv n (σ.restrictNormal (E.layer n))).toAdd =
      (E.layerGaloisEquiv m (σ.restrictNormal (E.layer m))).toAdd := by
  simp only [layerGaloisEquiv_restrictNormal, toAdd_ofAdd, ZMod.castHom_apply]
  exact PadicInt.cast_toZModPow m n hmn _

/-! ### A layer as an extension of a lower layer -/

/-- The `m`-th layer `Kₘ` as an algebra over the `n`-th layer `Kₙ` for `n ≤ m`, through the
inclusion `Kₙ ⊆ Kₘ` of intermediate fields. It is not an instance, because it depends on the proof
of `n ≤ m`; statements about `Kₘ / Kₙ` install it with `letI`. -/
noncomputable abbrev layerAlgebra {n m : ℕ} (h : n ≤ m) : Algebra (E.layer n) (E.layer m) :=
  (IntermediateField.inclusion (E.layer_mono h)).toRingHom.toAlgebra

/-- Along `layerAlgebra`, an element of `Kₙ` maps to the same element of `L`. -/
@[simp]
theorem coe_algebraMap_layerAlgebra {n m : ℕ} (h : n ≤ m) (x : E.layer n) :
    letI := E.layerAlgebra h
    ((algebraMap (E.layer n) (E.layer m) x : E.layer m) : L) = x :=
  (rfl)

/-- The base field, `Kₙ` and `Kₘ` form a scalar tower along `layerAlgebra`. -/
theorem isScalarTower_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    IsScalarTower K (E.layer n) (E.layer m) :=
  letI := E.layerAlgebra h
  .of_algebraMap_eq fun _ ↦ (rfl)

/-- Three layers `Kₙ ⊆ Kₘ ⊆ Kₖ` form a scalar tower along `layerAlgebra`. -/
theorem isScalarTower_layerAlgebra_layerAlgebra {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    letI := E.layerAlgebra hnm
    letI := E.layerAlgebra hmk
    letI := E.layerAlgebra (hnm.trans hmk)
    IsScalarTower (E.layer n) (E.layer m) (E.layer k) :=
  letI := E.layerAlgebra hnm
  letI := E.layerAlgebra hmk
  letI := E.layerAlgebra (hnm.trans hmk)
  .of_algebraMap_eq fun _ ↦ (rfl)

/-- **`[Kₘ : Kₙ] = p ^ (m - n)`** for `n ≤ m`, along `layerAlgebra`. -/
theorem finrank_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    Module.finrank (E.layer n) (E.layer m) = p ^ (m - n) := by
  let := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  have hmul := Module.finrank_mul_finrank K (E.layer n) (E.layer m)
  rw [finrank_layer, finrank_layer] at hmul
  refine Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) ?_
  rw [hmul, ← pow_add, Nat.add_sub_of_le h]

/-- `Kₘ` is Galois over `Kₙ` for `n ≤ m`, along `layerAlgebra`. -/
theorem isGalois_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    IsGalois (E.layer n) (E.layer m) :=
  letI := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  IsGalois.tower_top_of_isGalois K (E.layer n) (E.layer m)

/-- For `n ≤ m` and `γ ∈ Gal(L / K)`, the restriction of `γ ^ (i pⁿ)` to `Kₘ` fixes `Kₙ`. -/
theorem restrictNormal_pow_mul_pow_apply {n m : ℕ} (h : n ≤ m) (γ : Gal(L/K)) (i : ℕ)
    (x : E.layer n) :
    letI := E.layerAlgebra h
    (γ ^ (i * p ^ n)).restrictNormal (E.layer m) (algebraMap (E.layer n) (E.layer m) x) =
      algebraMap (E.layer n) (E.layer m) x := by
  let := E.layerAlgebra h
  have := E.isGalois
  apply Subtype.ext
  rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
    IntermediateField.algebraMap_apply, coe_algebraMap_layerAlgebra]
  refine E.mem_layer_iff.mp x.property _ ⟨i * (E.galEquiv γ).toAdd, ?_⟩
  rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- For a topological generator `γ` of `Gal(L / K)` and `n ≤ m`, the restrictions of the
`γ ^ (i pⁿ)` to `Kₘ` for `i < p ^ (m - n)` are pairwise distinct. -/
theorem injOn_restrictNormal_pow_mul_pow {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) :
    Set.InjOn (fun i : ℕ ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m))
      (Finset.range (p ^ (m - n))) := by
  intro i hi j hj hij
  have hu := hγ.map (PadicInt.toZModPow (p := p) m)
  have hcast := congrArg (fun σ ↦ (E.layerGaloisEquiv m σ).toAdd) hij
  simp only [layerGaloisEquiv_restrictNormal, toAdd_ofAdd, map_pow, toAdd_pow, nsmul_eq_mul,
    map_mul, map_natCast] at hcast
  rw [hu.mul_left_inj, ZMod.natCast_eq_natCast_iff, ← Nat.sub_add_cancel h, pow_add] at hcast
  exact (Nat.ModEq.mul_right_cancel' (pow_ne_zero n (Fact.out : p.Prime).ne_zero) hcast)
    |>.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-! ### The tower over a finite intermediate field -/

section TowerTop

variable (M : Type*) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]

/-- The index of the layer of `L / K` equal to the image of `M` in `L`, when `M` is finite over
`K`. It is characterized by `layer_towerIndex`. -/
noncomputable def towerIndex [FiniteDimensional K M] : ℕ :=
  have : FiniteDimensional K (IsScalarTower.toAlgHom K M L).fieldRange :=
    (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finiteDimensional
  (E.existsUnique_layer_eq (IsScalarTower.toAlgHom K M L).fieldRange).choose

/-- The layer of index `towerIndex` is the image of `M` in `L`. -/
theorem layer_towerIndex [FiniteDimensional K M] :
    E.layer (E.towerIndex M) = (IsScalarTower.toAlgHom K M L).fieldRange := by
  have : FiniteDimensional K (IsScalarTower.toAlgHom K M L).fieldRange :=
    (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finiteDimensional
  exact (E.existsUnique_layer_eq (IsScalarTower.toAlgHom K M L).fieldRange).choose_spec.1

/-- The degree of `M` over `K` is the `p`-power indexed by `towerIndex`. -/
theorem finrank_eq_pow_towerIndex [FiniteDimensional K M] :
    Module.finrank K M = p ^ E.towerIndex M := by
  rw [← E.finrank_layer (E.towerIndex M), E.layer_towerIndex]
  exact (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finrank_eq

/-- The subgroup of `Gal(L/K)` fixing `M` is the layer subgroup of index `towerIndex`. -/
theorem embeddingSubgroup_eq_layerSubgroup [FiniteDimensional K M] :
    embeddingSubgroup K M L = (E.layerSubgroup (E.towerIndex M)).toSubgroup := by
  have := E.isGalois
  rw [embeddingSubgroup_def, ← E.layer_towerIndex M]
  exact E.fixingSubgroup_layer _

/-- The original coordinate identifies `Gal(L/M)` with the level `p ^ towerIndex ℤ_p`. -/
private noncomputable def towerTopLevelEquiv [FiniteDimensional K M] :
    Gal(L/M) ≃ₜ* padicIntLevel p (E.towerIndex M) := by
  have := E.isGalois
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have : T2Space Gal(L/K) := krullTopology_t2
  let r : Gal(L/M) →ₜ* Gal(L/K) :=
    ⟨AlgEquiv.restrictScalarsHom K, AlgEquiv.continuous_restrictScalarsHom K M L⟩
  have hr : Topology.IsEmbedding r :=
    (r.continuous.isClosedEmbedding (AlgEquiv.restrictScalarsHom_injective K)).isEmbedding
  have hmap : (AlgEquiv.restrictScalarsHom K : Gal(L/M) →* Gal(L/K)).range.map
      E.galEquiv.toMonoidHom = (padicIntLevel p (E.towerIndex M)).toSubgroup := by
    rw [range_restrictScalarsHom_eq_embeddingSubgroup, E.embeddingSubgroup_eq_layerSubgroup M,
      E.layerSubgroup_toSubgroup, Subgroup.map_comap_eq_self_of_surjective E.galEquiv.surjective]
  exact (r.equivRangeOfIsEmbedding hr).trans (E.galEquiv.ofSubgroups _ _ hmap)

/-- **The tower over a finite intermediate field.** For a scalar tower `K → M → L` with `M`
finite over `K` inside a `ℤ_p`-extension `L / K`, the extension `L / M` is again a
`ℤ_p`-extension, with coordinate the old coordinate divided by `p ^ n` where `p ^ n = [M : K]`. -/
noncomputable def towerTopOfFinite [FiniteDimensional K M] : ZpExtension p M L where
  isGalois := by
    have := E.isGalois
    exact IsGalois.tower_top_of_isGalois K M L
  galEquiv := (E.towerTopLevelEquiv M).trans (padicIntLevelEquiv p (E.towerIndex M)).symm

/-- **The coordinate inclusion diagram.** Multiplying the new coordinate of an automorphism of
`L / M` by `p ^ n`, where `p ^ n = [M : K]`, gives the old coordinate of its restriction to
`L / K`. -/
theorem toAdd_galEquiv_towerTopOfFinite [FiniteDimensional K M] (σ : Gal(L/M)) :
    ((E.towerTopOfFinite M).galEquiv σ).toAdd * (p : ℤ_[p]) ^ E.towerIndex M =
      (E.galEquiv (σ.restrictScalars K)).toAdd := by
  simp only [towerTopOfFinite, ContinuousMulEquiv.trans_apply, toAdd_symm_padicIntLevelEquiv,
    towerTopLevelEquiv, ContinuousMonoidHom.equivRangeOfIsEmbedding_apply,
    ContinuousMonoidHom.coe_mk, AlgEquiv.restrictScalarsHom_apply]
  exact congrArg Multiplicative.toAdd (E.galEquiv.coe_ofSubgroups_apply _ _)

/-- The inverse coordinate diagram: an automorphism of the tower over `M` with coordinate `z`
restricts to an automorphism of `L / K` whose coordinate is `p ^ n * z`. -/
theorem toAdd_galEquiv_symm_towerTopOfFinite [FiniteDimensional K M]
    (z : Multiplicative ℤ_[p]) :
    (E.galEquiv (((E.towerTopOfFinite M).galEquiv.symm z).restrictScalars K)).toAdd =
      (p : ℤ_[p]) ^ E.towerIndex M * z.toAdd := by
  have h := E.toAdd_galEquiv_towerTopOfFinite M ((E.towerTopOfFinite M).galEquiv.symm z)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [← h, mul_comm]

/-- The image of the `m`-th layer subgroup of the tower over `M` under restriction of scalars is
the `(n + m)`-th layer subgroup of the original tower, where `n = towerIndex M`. -/
@[simp]
theorem map_restrictScalarsHom_layerSubgroup_towerTopOfFinite [FiniteDimensional K M]
    (m : ℕ) :
    Subgroup.map (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L))
        ((E.towerTopOfFinite M).layerSubgroup m).toSubgroup =
      (E.layerSubgroup (E.towerIndex M + m)).toSubgroup := by
  have hcomap : ((E.towerTopOfFinite M).layerSubgroup m).toSubgroup =
      (E.layerSubgroup (E.towerIndex M + m)).toSubgroup.comap
        (AlgEquiv.restrictScalarsHom K) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [Subgroup.mem_comap, AlgEquiv.restrictScalarsHom_apply]
    refine ((E.towerTopOfFinite M).mem_layerSubgroup_iff (n := m) (σ := σ)).trans
      (Iff.trans ?_ (E.mem_layerSubgroup_iff (n := E.towerIndex M + m)
        (σ := σ.restrictScalars K)).symm)
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← E.toAdd_galEquiv_towerTopOfFinite M σ, Nat.add_comm, pow_add,
      mul_dvd_mul_iff_right (pow_ne_zero _ hp)]
  rw [hcomap]
  apply Subgroup.map_comap_eq_self
  rw [range_restrictScalarsHom_eq_embeddingSubgroup, E.embeddingSubgroup_eq_layerSubgroup M,
    OpenNormalSubgroup.toSubgroup_le]
  exact E.layerSubgroup_antitone (Nat.le_add_right _ _)

/-- **The layers of the tower over a finite intermediate field are shifted layers of the original
tower.** The `m`-th layer of the tower over `M`, viewed over `K`, is the `(n + m)`-th layer of the
original tower, where `n = towerIndex M`. -/
@[simp]
theorem restrictScalars_layer_towerTopOfFinite [FiniteDimensional K M] (m : ℕ) :
    ((E.towerTopOfFinite M).layer m).restrictScalars K =
      E.layer (E.towerIndex M + m) := by
  simp only [layer]
  rw [IntermediateField.restrictScalars_fixedField,
    E.map_restrictScalarsHom_layerSubgroup_towerTopOfFinite M m]

/-- The index of the layer `E.layer n` is `n`. -/
@[simp]
theorem towerIndex_layer (n : ℕ) : E.towerIndex (E.layer n) = n := by
  exact E.layer_strictMono.injective
    ((E.layer_towerIndex (E.layer n)).trans (E.layer n).fieldRange_val)

-- The tower over the `n`-th layer has the original layers shifted by `n`.
example (n m : ℕ) :
    ((E.towerTopOfFinite (E.layer n)).layer m).restrictScalars K = E.layer (n + m) := by
  simp only [restrictScalars_layer_towerTopOfFinite, towerIndex_layer]

end TowerTop

end ZpExtension

end TauCeti
