/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Prime
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Congruence
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Units
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# The profinite group `GL₂(ℤ̂)`

The profinite general linear group `GL₂(ℤ̂)` is `GL (Fin 2) (Additive zHat.{0})`, where
`Additive zHat` is the ring of profinite integers. Because `Additive zHat` is a compact, totally
disconnected topological commutative ring, entrywise product and unit topologies make `GL₂(ℤ̂)` a
compact, totally disconnected, Hausdorff topological group.

Entrywise reduction modulo `n : ℕ+` gives continuous surjective group homomorphisms
`GL2Zhat.red n : GL2Zhat →* GL (Fin 2) (ZMod n)`, whose kernels are the open normal principal
congruence subgroups `GL2Zhat.Gamma n`. These reductions separate points and identify `GL₂(ℤ̂)` as
the inverse limit of the finite groups `GL₂(ℤ / n)`. The subgroups `Gamma n` form a neighborhood
basis of `1`, so every open subgroup of `GL₂(ℤ̂)` contains some `Gamma n`.

The Chinese remainder decomposition `Additive zHat ≃+* ∀ ℓ : Nat.Primes, ℤ_[ℓ]` induces a
topological group isomorphism
`GL2Zhat.equivPiPadicInt : GL2Zhat ≃ₜ* ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]`, yielding continuous
open surjective `ℓ`-adic projections `GL2Zhat.proj ℓ` and the join identity
`Gamma (PNat.gcd m n) = Gamma m ⊔ Gamma n`.

## Main definitions

* `TauCeti.GL2Zhat`: the profinite group `GL (Fin 2) (Additive zHat.{0})`.
* `TauCeti.GL2Zhat.red`: reduction modulo `n : ℕ+`, `GL2Zhat →* GL (Fin 2) (ZMod n)`.
* `TauCeti.GL2Zhat.Gamma`: the principal congruence subgroup `ker (red n) : OpenSubgroup GL2Zhat`.
* `TauCeti.GL2Zhat.SL2Zhat`: the closed normal subgroup `ker det : Subgroup GL2Zhat`.
* `TauCeti.GL2Zhat.proj`: the `ℓ`-adic projection `GL2Zhat →* GL (Fin 2) ℤ_[ℓ]`.
* `TauCeti.GL2Zhat.equivPiPadicInt`: the topological group isomorphism
  `GL2Zhat ≃ₜ* ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]`.

## Main results

* `TauCeti.GL2Zhat.red_surjective`: reduction modulo every `n : ℕ+` is surjective.
* `TauCeti.GL2Zhat.ext_of_red`, `TauCeti.GL2Zhat.ext_iff_red`,
  `TauCeti.GL2Zhat.continuous_iff_forall_continuous_red`,
  `TauCeti.GL2Zhat.existsUnique_forall_red_eq`: inverse-limit properties of `GL₂(ℤ̂)`.
* `TauCeti.GL2Zhat.Gamma_le_Gamma_iff`, `TauCeti.GL2Zhat.Gamma_lcm_eq_inf`,
  `TauCeti.GL2Zhat.Gamma_gcd_eq_sup`: lattice and divisibility laws for `Gamma`.
* `TauCeti.GL2Zhat.nhds_one_hasBasis_Gamma`, `OpenSubgroup.exists_gl2Gamma_le`: `Gamma n` forms a
  neighborhood basis of `1` and every open subgroup of `GL₂(ℤ̂)` contains some `Gamma n`.
* `TauCeti.GL2Zhat.det_red`, `TauCeti.GL2Zhat.det_comp_red`, `TauCeti.GL2Zhat.SL2Zhat_eq_ker_det`:
  determinant compatibility with reduction and kernel description of `SL₂(ℤ̂)`.
* `TauCeti.GL2Zhat.isOpenMap_proj`, `TauCeti.GL2Zhat.proj_surjective`,
  `TauCeti.GL2Zhat.redPadicIntPow_proj`: properties of the `ℓ`-adic projections and their
  compatibility with reduction modulo `ℓ ^ k`.
* `TauCeti.GL2Zhat.index_Gamma`: `[GL₂(ℤ̂) : Gamma n] = |GL₂(ℤ / n)|`.

## References

* D. Zywina, *On the possible images of the mod `ℓ` representations associated to elliptic curves
  over `ℚ`*, arXiv:1508.07660, §3.
-/

public section

namespace TauCeti

open Matrix Filter Topology

/-- The profinite group `GL₂(ℤ̂) = GL (Fin 2) (Additive zHat.{0})`. -/
abbrev GL2Zhat : Type := GL (Fin 2) (Additive zHat.{0})

namespace GL2Zhat

section Reduction

/-- Reduction modulo `n : ℕ+`, given by entrywise reduction `zHat.toZMod n`. -/
noncomputable def red (n : ℕ+) : GL2Zhat →* GL (Fin 2) (ZMod n) :=
  GeneralLinearGroup.map (zHat.toZMod n)

/-- `red n` is the entrywise map induced by `zHat.toZMod n`. -/
theorem red_eq_map (n : ℕ+) : red n = GeneralLinearGroup.map (zHat.toZMod n) :=
  (rfl)

@[simp]
theorem red_apply (n : ℕ+) (g : GL2Zhat) (i j : Fin 2) :
    (red n g : Matrix (Fin 2) (Fin 2) (ZMod n)) i j =
      zHat.toZMod n ((g : Matrix (Fin 2) (Fin 2) (Additive zHat.{0})) i j) := by
  simp [red]

/-- Reduction modulo `n` commutes with negation. -/
@[simp]
theorem red_neg (n : ℕ+) (g : GL2Zhat) : red n (-g) = -red n g :=
  GeneralLinearGroup.map_neg _ g

/-- Reduction modulo `n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_red (n : ℕ+) : Continuous (red n) :=
  (zHat.continuous_toZMod n).generalLinearGroup_map

/-- Reduction modulo `n : ℕ+` is surjective onto `GL₂(ℤ / n)`. -/
theorem red_surjective (n : ℕ+) : Function.Surjective (red n) := fun g ↦ by
  obtain ⟨u, hu⟩ := zHat.unitsMap_toZMod_surjective.{0} n g.det
  obtain ⟨g', hg', _⟩ := TauCeti.exists_map_eq_and_det_eq n (zHat.toZMod n) g hu
  exact ⟨g', hg'⟩

/-- Compatibility of reductions along divisibility. -/
@[simp]
theorem map_castHom_red {m n : ℕ+} (h : (m : ℕ) ∣ n) (g : GL2Zhat) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (red n g) = red m g := by
  ext i j
  simp [zHat.cast_toZMod h]

/-- Compatibility of reductions along divisibility, as an equality of group homomorphisms. -/
theorem map_castHom_comp_red {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (GeneralLinearGroup.map (ZMod.castHom h (ZMod m))).comp (red n) = red m :=
  MonoidHom.ext (map_castHom_red h)

/-- An element of `GL₂(ℤ̂)` is determined by its reductions modulo every `n : ℕ+`. -/
theorem ext_of_red {g₁ g₂ : GL2Zhat} (h : ∀ n : ℕ+, red n g₁ = red n g₂) : g₁ = g₂ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact zHat.ext_of_toZMod fun n ↦ by
    have hn := congrArg (fun x : GL (Fin 2) (ZMod n) ↦ (x : Matrix (Fin 2) (Fin 2) (ZMod n)) i j)
      (h n)
    simpa [red_apply] using hn

/-- Two elements of `GL₂(ℤ̂)` are equal iff all their finite-level reductions agree. -/
theorem ext_iff_red {g₁ g₂ : GL2Zhat} : g₁ = g₂ ↔ ∀ n : ℕ+, red n g₁ = red n g₂ :=
  ⟨fun h _ ↦ h ▸ rfl, ext_of_red⟩

/-- **Inverse limit property of `GL₂(ℤ̂)`.** A compatible family of elements in `GL₂(ℤ / n)`
lifts uniquely to `GL₂(ℤ̂)`. -/
theorem existsUnique_forall_red_eq (g : ∀ n : ℕ+, GL (Fin 2) (ZMod n))
    (hg : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n),
      GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (g n) = g m) :
    ∃! a : GL2Zhat, ∀ n : ℕ+, red n a = g n := by
  have hentry (i j : Fin 2) : ∃! x : Additive zHat.{0},
      ∀ n : ℕ+, zHat.toZMod n x = (g n : Matrix (Fin 2) (Fin 2) (ZMod n)) i j :=
    zHat.existsUnique_forall_toZMod_eq (fun n ↦ (g n : Matrix (Fin 2) (Fin 2) (ZMod n)) i j)
      fun m n h ↦ by
        simpa using congrArg
          (fun y : GL (Fin 2) (ZMod m) ↦ (y : Matrix (Fin 2) (Fin 2) (ZMod m)) i j) (hg m n h)
  choose A hA _ using hentry
  have hunit : IsUnit (Matrix.of A).det := by
    rw [zHat.isUnit_iff_toZMod]
    intro n
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hmat : (Matrix.of A).map (zHat.toZMod n) = (g n : Matrix (Fin 2) (Fin 2) (ZMod n)) := by
      ext i j
      exact hA i j n
    rw [hmat]
    exact Matrix.isUnits_det_units (g n)
  refine ⟨GeneralLinearGroup.mk'' (Matrix.of A) hunit, fun n ↦ ?_, fun b hb ↦ ext_of_red fun n ↦ ?_⟩
  · ext i j
    exact hA i j n
  · rw [hb n]
    ext i j
    exact (hA i j n).symm

end Reduction

section CongruenceSubgroups

/-- The principal congruence subgroup of level `n : ℕ+`, `ker (red n) : OpenSubgroup GL2Zhat`. -/
noncomputable def Gamma (n : ℕ+) : OpenSubgroup GL2Zhat where
  toSubgroup := (red n).ker
  isOpen' := (isOpen_discrete {1}).preimage (continuous_red n)

/-- The underlying subgroup of `Gamma n` is the kernel of `red n`. -/
theorem toSubgroup_Gamma (n : ℕ+) : (Gamma n).toSubgroup = (red n).ker :=
  (rfl)

@[simp]
theorem mem_Gamma_iff (n : ℕ+) (g : GL2Zhat) : g ∈ Gamma n ↔ red n g = 1 :=
  Iff.rfl

instance normal_Gamma (n : ℕ+) : (Gamma n).toSubgroup.Normal :=
  (red n).normal_ker

/-- `Gamma 1` is the whole group `GL₂(ℤ̂)`. -/
@[simp]
theorem Gamma_one : Gamma 1 = ⊤ :=
  OpenSubgroup.ext fun g ↦ by
    simp only [mem_Gamma_iff, OpenSubgroup.mem_top, iff_true]
    ext i j
    simp only [PNat.one_coe]
    exact Subsingleton.elim _ _

/-- `Gamma n ≤ Gamma m` whenever `m ∣ n`. -/
theorem Gamma_le_Gamma_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) : Gamma n ≤ Gamma m := by
  intro g hg
  rw [mem_Gamma_iff, ← map_castHom_red h, hg, map_one]

/-- Divisibility characterization of inclusions among principal congruence subgroups:
`Gamma n ≤ Gamma m ↔ m ∣ n`. -/
theorem Gamma_le_Gamma_iff {m n : ℕ+} : Gamma n ≤ Gamma m ↔ (m : ℕ) ∣ n := by
  refine ⟨fun h ↦ ?_, Gamma_le_Gamma_of_dvd⟩
  let g : GL2Zhat := GeneralLinearGroup.upperRightHom (n : Additive zHat.{0})
  have hgn : g ∈ Gamma n := by
    rw [mem_Gamma_iff, red, GeneralLinearGroup.map_upperRightHom, map_natCast,
      ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hgm : GeneralLinearGroup.upperRightHom (n : ZMod m) =
      GeneralLinearGroup.upperRightHom (0 : ZMod m) := by
    calc GeneralLinearGroup.upperRightHom (n : ZMod m)
        = GeneralLinearGroup.upperRightHom (zHat.toZMod m (n : Additive zHat.{0})) :=
            congrArg GeneralLinearGroup.upperRightHom
              (map_natCast (zHat.toZMod m) (n : ℕ)).symm
      _ = red m g :=
            (GeneralLinearGroup.map_upperRightHom (zHat.toZMod m) (n : Additive zHat.{0})).symm
      _ = 1 := (mem_Gamma_iff m g).mp (h hgn)
      _ = GeneralLinearGroup.upperRightHom (0 : ZMod m) :=
            (AddChar.map_zero_eq_one _).symm
  exact (ZMod.natCast_eq_zero_iff n m).mp (GeneralLinearGroup.injective_upperRightHom hgm)

private theorem gl_zmod_eq_of_forall_map_castHom_eq_of_prime_pow_dvd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {g₁ g₂ : GL ι (ZMod n)}
    (h : ∀ (p k : ℕ) (_hp : p.Prime) (_hk : k ≠ 0) (hpk : p ^ k ∣ n),
      GeneralLinearGroup.map (ZMod.castHom hpk (ZMod (p ^ k))) g₁ =
        GeneralLinearGroup.map (ZMod.castHom hpk (ZMod (p ^ k))) g₂) :
    g₁ = g₂ := by
  ext i j
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ ?_
  have hcast := congrArg
    (fun x : GL ι (ZMod (p ^ k)) ↦ (x : Matrix ι ι (ZMod (p ^ k))) i j)
    (h p k hp hk hpk)
  simpa [GeneralLinearGroup.map_apply, ZMod.castHom_apply] using hcast

private theorem mem_Gamma_of_forall_prime_pow {n : ℕ+} {g : GL2Zhat}
    (h : ∀ (p k : ℕ) (hp : p.Prime), p ^ k ∣ n →
      red ⟨p ^ k, pow_pos hp.pos k⟩ g = 1) : g ∈ Gamma n := by
  rw [mem_Gamma_iff]
  refine gl_zmod_eq_of_forall_map_castHom_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ ?_
  exact (map_castHom_red (m := ⟨p ^ k, pow_pos hp.pos k⟩) hpk g).trans
    ((h p k hp hpk).trans (map_one _).symm)

/-- The intersection of `Gamma m` and `Gamma n` is `Gamma (PNat.lcm m n)`. -/
theorem Gamma_lcm_eq_inf (m n : ℕ+) :
    Gamma (PNat.lcm m n) = Gamma m ⊓ Gamma n := by
  apply le_antisymm
  · exact le_inf (Gamma_le_Gamma_of_dvd (PNat.lcm_coe m n ▸ Nat.dvd_lcm_left _ _))
      (Gamma_le_Gamma_of_dvd (PNat.lcm_coe m n ▸ Nat.dvd_lcm_right _ _))
  · intro g hg
    refine mem_Gamma_of_forall_prime_pow fun p k hp hpk ↦ ?_
    have hle : k ≤ (Nat.lcm m n).factorization p := by
      rw [← PNat.lcm_coe m n]
      exact (hp.pow_dvd_iff_le_factorization (PNat.lcm m n).ne_zero).mp hpk
    rw [Nat.factorization_lcm m.ne_zero n.ne_zero, Finsupp.sup_apply, le_max_iff] at hle
    rcases hle with hm | hn
    · exact Gamma_le_Gamma_of_dvd ((hp.pow_dvd_iff_le_factorization m.ne_zero).mpr hm) hg.1
    · exact Gamma_le_Gamma_of_dvd ((hp.pow_dvd_iff_le_factorization n.ne_zero).mpr hn) hg.2

/-- The principal congruence subgroups intersect to the trivial subgroup. -/
theorem iInf_Gamma_eq_bot : (⨅ n : ℕ+, (Gamma n).toSubgroup) = ⊥ := by
  ext g
  simp [Subgroup.mem_iInf, ext_iff_red]

/-- Continuity into `GL₂(ℤ̂)` is detected by the finite-level reductions. -/
theorem continuous_iff_forall_continuous_red {X : Type*} [TopologicalSpace X] {f : X → GL2Zhat} :
    Continuous f ↔ ∀ n : ℕ+, Continuous fun x ↦ red n (f x) := by
  rw [TauCeti.continuous_iff_forall_continuous_mk_of_iInf_eq_bot
    (fun n ↦ (Gamma n).isClosed) iInf_Gamma_eq_bot]
  refine forall_congr' fun n ↦ ?_
  let e : GL2Zhat ⧸ (Gamma n).toSubgroup ≃* GL (Fin 2) (ZMod n) :=
    QuotientGroup.quotientKerEquivOfSurjective (red n) (red_surjective n)
  have : DiscreteTopology (GL2Zhat ⧸ (Gamma n).toSubgroup) :=
    QuotientGroup.discreteTopology (Gamma n).isOpen
  refine ⟨fun hc ↦ (continuous_of_discreteTopology (f := ⇑e)).comp hc, fun hc ↦ ?_⟩
  exact ((continuous_of_discreteTopology (f := ⇑e.symm)).comp hc).congr fun x ↦
    e.symm_apply_apply (f x : GL2Zhat ⧸ (Gamma n).toSubgroup)

/-- The principal congruence subgroups `Gamma n` form a neighborhood basis of `1` in
`GL₂(ℤ̂)`. -/
theorem nhds_one_hasBasis_Gamma :
    (𝓝 (1 : GL2Zhat)).HasBasis (fun _ : ℕ+ ↦ True) fun n ↦ (Gamma n : Set GL2Zhat) :=
  TauCeti.hasBasis_nhds_one_of_directed_of_iInf_eq_bot
    (fun m n ↦ ⟨m * n,
      Gamma_le_Gamma_of_dvd (PNat.mul_coe m n ▸ dvd_mul_right (m : ℕ) n),
      Gamma_le_Gamma_of_dvd (PNat.mul_coe m n ▸ dvd_mul_left (n : ℕ) m)⟩)
    (fun n ↦ (Gamma n).isOpen) iInf_Gamma_eq_bot

/-- **Every open subgroup of `GL₂(ℤ̂)` contains a principal congruence subgroup `Gamma n`.** -/
theorem _root_.OpenSubgroup.exists_gl2Gamma_le (H : OpenSubgroup GL2Zhat) :
    ∃ n : ℕ+, Gamma n ≤ H := by
  obtain ⟨n, -, hn⟩ := nhds_one_hasBasis_Gamma.mem_iff.mp H.mem_nhds_one
  exact ⟨n, hn⟩

/-- The index of `Gamma n` in `GL₂(ℤ̂)` is `|GL₂(ℤ / n)|`. -/
theorem index_Gamma (n : ℕ+) :
    (Gamma n).toSubgroup.index = Nat.card (GL (Fin 2) (ZMod n)) := by
  rw [toSubgroup_Gamma, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (red_surjective n), Subgroup.card_top]

end CongruenceSubgroups

section DeterminantAndSL2

/-- Reduction modulo `n` commutes with the determinant. -/
@[simp]
theorem det_red (n : ℕ+) (g : GL2Zhat) :
    GeneralLinearGroup.det (red n g) =
      Units.map (zHat.toZMod n : Additive zHat.{0} →* ZMod n) (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det (zHat.toZMod n) g

/-- Reduction modulo `n` commutes with the determinant, as an equality of group homomorphisms. -/
theorem det_comp_red (n : ℕ+) :
    GeneralLinearGroup.det.comp (red n) =
      (Units.map (zHat.toZMod n : Additive zHat.{0} →* ZMod n)).comp
        (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) :=
  MonoidHom.ext (det_red n)

/-- `SL₂(ℤ̂)`, the kernel of the determinant homomorphism on `GL₂(ℤ̂)`. -/
noncomputable def SL2Zhat : Subgroup GL2Zhat :=
  (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ).ker

/-- `SL₂(ℤ̂)` is the kernel of `GeneralLinearGroup.det` on `GL₂(ℤ̂)`. -/
theorem SL2Zhat_eq_ker_det :
    SL2Zhat = (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ).ker :=
  (rfl)

@[simp]
theorem mem_SL2Zhat_iff (g : GL2Zhat) : g ∈ SL2Zhat ↔ GeneralLinearGroup.det g = 1 :=
  Iff.rfl

/-- `SL₂(ℤ̂)` is a closed subgroup of `GL₂(ℤ̂)`. -/
theorem isClosed_SL2Zhat : IsClosed (SL2Zhat : Set GL2Zhat) :=
  isClosed_singleton.preimage GeneralLinearGroup.continuous_det

instance normal_SL2Zhat : SL2Zhat.Normal :=
  (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ).normal_ker

end DeterminantAndSL2

section ProductDecomposition

/-- The `ℓ`-adic projection `GL₂(ℤ̂) →* GL₂(ℤ_ℓ)` induced by `zHat.component ℓ`. -/
noncomputable def proj (ℓ : Nat.Primes) : GL2Zhat →* GL (Fin 2) ℤ_[ℓ] :=
  GeneralLinearGroup.map (zHat.component ℓ)

@[simp]
theorem proj_apply (ℓ : Nat.Primes) (g : GL2Zhat) (i j : Fin 2) :
    (proj ℓ g : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) i j =
      zHat.component ℓ ((g : Matrix (Fin 2) (Fin 2) (Additive zHat.{0})) i j) := by
  simp [proj]

/-- Each `ℓ`-adic projection is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj (ℓ : Nat.Primes) : Continuous (proj ℓ) :=
  (zHat.continuous_component ℓ).generalLinearGroup_map

/-- **Product decomposition of `GL₂(ℤ̂)`.** The Chinese remainder decomposition of `ℤ̂` induces a
topological group isomorphism `GL₂(ℤ̂) ≃ₜ* ∀ ℓ : Nat.Primes, GL₂(ℤ_ℓ)`. -/
noncomputable def equivPiPadicInt : GL2Zhat ≃ₜ* ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] :=
  let e : GL2Zhat ≃* ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] :=
    (GeneralLinearGroup.mapEquiv (Fin 2) zHat.ringEquivPiPadicInt.{0}).trans
      (GeneralLinearGroup.piEquiv _)
  have hcont : Continuous e := by
    refine continuous_pi fun ℓ ↦ (continuous_proj ℓ).congr fun g ↦ ?_
    ext i j
    simp [e, zHat.ringEquivPiPadicInt_apply]
  ContinuousMulEquiv.mk e hcont (hcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

@[simp]
theorem equivPiPadicInt_apply (g : GL2Zhat) (ℓ : Nat.Primes) :
    equivPiPadicInt g ℓ = proj ℓ g := by
  ext i j
  simp [equivPiPadicInt, zHat.ringEquivPiPadicInt_apply]

@[simp]
theorem proj_equivPiPadicInt_symm (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) (ℓ : Nat.Primes) :
    proj ℓ (equivPiPadicInt.symm f) = f ℓ := by
  rw [← equivPiPadicInt_apply]
  exact congrFun (equivPiPadicInt.apply_symm_apply f) ℓ

/-- Each `ℓ`-adic projection is surjective. -/
theorem proj_surjective (ℓ : Nat.Primes) : Function.Surjective (proj ℓ) := fun A ↦ by
  classical
  refine ⟨equivPiPadicInt.symm (Pi.mulSingle ℓ A), ?_⟩
  simp

/-- Each `ℓ`-adic projection is an open map. -/
theorem isOpenMap_proj (ℓ : Nat.Primes) : IsOpenMap (proj ℓ) := by
  have h : (proj ℓ : GL2Zhat → GL (Fin 2) ℤ_[ℓ]) = Function.eval ℓ ∘ equivPiPadicInt :=
    funext fun g ↦ (equivPiPadicInt_apply g ℓ).symm
  rw [h]
  exact (isOpenMap_eval ℓ).comp equivPiPadicInt.toHomeomorph.isOpenMap

/-- Reducing the `ℓ`-adic projection modulo `ℓ ^ k` agrees with `red (ℓ ^ k)`. -/
@[simp]
theorem redPadicIntPow_proj (ℓ : Nat.Primes) (k : ℕ) (g : GL2Zhat) :
    redPadicIntPow (ℓ : ℕ) k (proj ℓ g) = red ⟨(ℓ : ℕ) ^ k, pow_pos ℓ.property.pos k⟩ g := by
  ext i j
  simp only [redPadicIntPow_apply, proj_apply, zHat.toZModPow_component]
  exact (red_apply ⟨(ℓ : ℕ) ^ k, pow_pos ℓ.property.pos k⟩ g i j).symm

/-- Membership in `Gamma n` is checked prime-power by prime-power on the `ℓ`-adic projections. -/
theorem mem_Gamma_iff_forall_proj {n : ℕ+} {g : GL2Zhat} :
    g ∈ Gamma n ↔ ∀ ℓ : Nat.Primes,
      redPadicIntPow (ℓ : ℕ) ((n : ℕ).factorization ℓ) (proj ℓ g) = 1 := by
  constructor
  · intro hg ℓ
    rw [redPadicIntPow_proj]
    have hdvd : (ℓ : ℕ) ^ (n : ℕ).factorization ℓ ∣ n :=
      Nat.ordProj_dvd n ℓ
    exact (mem_Gamma_iff _ g).mp (Gamma_le_Gamma_of_dvd hdvd hg)
  · intro h
    refine mem_Gamma_of_forall_prime_pow fun p k hp hpk ↦ ?_
    have hle : k ≤ (n : ℕ).factorization p :=
      (hp.pow_dvd_iff_le_factorization n.ne_zero).mp hpk
    have : Fact p.Prime := ⟨hp⟩
    let ℓ : Nat.Primes := ⟨p, hp⟩
    let m : ℕ+ := ⟨p ^ (n : ℕ).factorization p, pow_pos hp.pos _⟩
    let q : ℕ+ := ⟨p ^ k, pow_pos hp.pos k⟩
    have hm_eq : redPadicIntPow (ℓ : ℕ) ((n : ℕ).factorization ℓ) (proj ℓ g) = red m g :=
      redPadicIntPow_proj ℓ ((n : ℕ).factorization ℓ) g
    have hm1 : red m g = 1 := hm_eq.symm.trans (h ℓ)
    have hqm : (q : ℕ) ∣ m := pow_dvd_pow p hle
    rw [← map_castHom_red hqm g, hm1, map_one]

/-- **Join law for principal congruence subgroups:**
`Gamma (PNat.gcd m n) = Gamma m ⊔ Gamma n`. -/
theorem Gamma_gcd_eq_sup (m n : ℕ+) :
    Gamma (PNat.gcd m n) = Gamma m ⊔ Gamma n := by
  apply OpenSubgroup.toSubgroup_injective
  rw [OpenSubgroup.toSubgroup_sup]
  refine Subgroup.eq_sup_of_mulEquiv_pi_antitone equivPiPadicInt.toMulEquiv
    (fun ℓ e ↦ (redPadicIntPow (ℓ : ℕ) e).ker) (fun _ _ _ h ↦ ker_redPadicIntPow_le_of_le h)
    (a := fun ℓ ↦ (m : ℕ).factorization ℓ) (b := fun ℓ ↦ (n : ℕ).factorization ℓ)
    (fun g ↦ by simpa using mem_Gamma_iff_forall_proj (n := m) (g := g))
    (fun g ↦ by simpa using mem_Gamma_iff_forall_proj (n := n) (g := g)) fun g ↦ ?_
  refine (mem_Gamma_iff_forall_proj (n := PNat.gcd m n) (g := g)).trans
    (forall_congr' fun ℓ ↦ ?_)
  have he : (PNat.gcd m n : ℕ).factorization ℓ =
      min ((m : ℕ).factorization ℓ) ((n : ℕ).factorization ℓ) := by
    rw [PNat.gcd_coe, Nat.factorization_gcd m.ne_zero n.ne_zero]
    rfl
  simpa using (congrArg (fun e ↦ redPadicIntPow (ℓ : ℕ) e (proj ℓ g) = 1) he).to_iff

/-- Two principal congruence subgroups of coprime moduli generate `GL₂(ℤ̂)`. -/
theorem Gamma_sup_Gamma_eq_top_of_coprime {m n : ℕ+} (h : Nat.Coprime m n) :
    Gamma m ⊔ Gamma n = ⊤ :=
  (Gamma_gcd_eq_sup m n).symm.trans ((congrArg Gamma (Subtype.ext h)).trans Gamma_one)

end ProductDecomposition

end GL2Zhat

end TauCeti
