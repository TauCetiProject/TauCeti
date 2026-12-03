/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.LinearAlgebra.Projection
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Duals of a projected lattice over `ℚ(√-3)`

A check of the duality of projection and intersection for lattices of a hermitian form
(`LinearMap.dualSubmodule_map_projectionOnto_orthogonalBilin`) and of the bound on the dual index
of a projected lattice (`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`).

Let `E = ℚ(√-3)` (the model `QuadraticAlgebra ℚ (-3) 0`), with conjugation `σ` and ring of
integers `O_E`, in which `2` is inert. On `V = E²` take the standard hermitian form
`H(x, y) = σ(x₀) y₀ + σ(x₁) y₁`, the unimodular lattice `M = O_E²` (`M^∨ = M`), the line
`Z = E (1, 1)`, with `Z^⊥ = {x | x₀ + x₁ = 0}`, and the projection `P x = ((x₀ + x₁) / 2) (1, 1)`
onto `Z` along `Z^⊥`. Then, duals in `Z` being taken for the restricted form:

* `P M = O_E (1, 1) / 2` and `M ∩ Z = O_E (1, 1)`;
* `(P M)^∨ = M^∨ ∩ Z = O_E (1, 1)`;
* `(M ∩ Z)^∨ = P (M^∨) = O_E (1, 1) / 2`;
* `P M / (P M ∩ (P M)^∨)` is `O_E / 2 O_E`, of length `1` over `O_E`, because `2 O_E` is maximal
  (an element of `O_E` outside `2 O_E` has odd norm);
* `P M / (M ∩ Z)` also has length `1`, so with `𝔞 = O_E` the bound
  `length (P M / (P M ∩ (P M)^∨)) ≤ length (P M / (M ∩ Z)) + dim Z · v(𝔞)` is the equality
  `1 = 1 + 0`.

The quotient modules are formed for the images of these lattices of `Z` in `E²` (`toV`).
-/

public section

open NumberField QuadraticAlgebra Module

namespace TauCeti.EisensteinDualLatticeExamples

/-- `-3` is not a square, so `QuadraticAlgebra ℚ (-3) 0` is a field. -/
instance instFactNotIsSquare : Fact (¬ IsSquare (-3 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- The field `E = ℚ(√-3)`, as the model `QuadraticAlgebra ℚ (-3) 0`. -/
abbrev E : Type := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0

/-- The ring of integers `O_E` of `E = ℚ(√-3)`. -/
abbrev OE : Type := 𝓞 E

/-- An element of `E` lies in `O_E` exactly when `re - im` and `2 im` are integers. -/
theorem mem_one_iff (x : E) :
    x ∈ (1 : Submodule OE E) ↔ (∃ m : ℤ, x.re - x.im = m) ∧ ∃ n : ℤ, 2 * x.im = n := by
  have hsf : Squarefree (-3 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_three)).squarefree
  rw [← isIntegral_iff_of_mod_four_eq_one (d := -3) hsf (by decide), Submodule.mem_one]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

/-- The conjugation `σ` of `E`. -/
abbrev σ : E →+* E := starRingEnd E

/-- `σ` maps `O_E` into itself. -/
theorem σ_mem_one (r : OE) : σ (algebraMap OE E r) ∈ (1 : Submodule OE E) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := (mem_one_iff _).mp (Submodule.mem_one.mpr ⟨r, rfl⟩)
  refine (mem_one_iff _).mpr ⟨⟨m + n, ?_⟩, -n, ?_⟩
  · simp only [σ, starRingEnd_apply, re_star, im_star]
    push_cast
    linarith
  · simp only [σ, starRingEnd_apply, im_star]
    push_cast
    linarith

/-- The standard hermitian form `H(x, y) = σ(x₀) y₀ + σ(x₁) y₁` on `E²`. -/
noncomputable def H : (Fin 2 → E) →ₛₗ[σ] (Fin 2 → E) →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id E) (fun x y ↦ σ (x 0) * y 0 + σ (x 1) * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- The value of the hermitian form. -/
theorem H_apply (x y : Fin 2 → E) : H x y = σ (x 0) * y 0 + σ (x 1) * y 1 :=
  (rfl)

/-- `σ` is an involution. -/
theorem σ_σ (x : E) : σ (σ x) = x := star_star x

/-- `x ∈ O_E` if and only if `σ x ∈ O_E`. -/
theorem σ_mem_one_iff {x : E} : σ x ∈ (1 : Submodule OE E) ↔ x ∈ (1 : Submodule OE E) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    simpa [hr, σ_σ] using σ_mem_one r
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp h
    exact σ_mem_one r

/-- `O_E` is closed under products. -/
theorem mul_mem_one {x y : E} (hx : x ∈ (1 : Submodule OE E)) (hy : y ∈ (1 : Submodule OE E)) :
    x * y ∈ (1 : Submodule OE E) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
  obtain ⟨s, rfl⟩ := Submodule.mem_one.mp hy
  exact Submodule.mem_one.mpr ⟨r * s, map_mul _ _ _⟩

/-- The vector `(1, 1)` of `E²`. -/
abbrev u : Fin 2 → E := ![1, 1]

/-- The line `Z = E (1, 1)`. -/
abbrev Z : Submodule E (Fin 2 → E) := E ∙ u

/-- `Z^⊥ = {x | x₀ + x₁ = 0}`. -/
theorem mem_orthogonalBilin_Z {x : Fin 2 → E} : x ∈ Z.orthogonalBilin H ↔ x 0 + x 1 = 0 := by
  rw [Submodule.mem_orthogonalBilin]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · simpa [H_apply] using h u (Submodule.mem_span_singleton_self u)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
    simp only [H_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
    rw [← mul_add, h, mul_zero]

/-- `V = Z ⊕ Z^⊥`. -/
theorem isCompl_Z : IsCompl Z (Z.orthogonalBilin H) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h := mem_orthogonalBilin_Z.mp hx'
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at h
    have hc : c = 0 := by
      have : (2 : E) * c = 0 := by rw [two_mul, h]
      simpa using this
    rw [hc, zero_smul]
  · refine Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦
      ⟨((x 0 + x 1) / 2) • u, x - ((x 0 + x 1) / 2) • u,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, mem_orthogonalBilin_Z.mpr ?_, by abel⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    ring

/-- The projection onto `Z` along `Z^⊥` is `P x = ((x₀ + x₁) / 2) (1, 1)`. -/
theorem projection_apply (x : Fin 2 → E) :
    Z.projection _ isCompl_Z x = ((x 0 + x 1) / 2) • u :=
  Submodule.projection_apply_eq_of_mem_of_sub_mem isCompl_Z
    (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) (mem_orthogonalBilin_Z.mpr (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      ring))

/-- The lattice `M = O_E²`. -/
abbrev M : Submodule OE (Fin 2 → E) :=
  Submodule.pi Set.univ fun _ ↦ (1 : Submodule OE E)

/-- `x ∈ M` if and only if both coordinates of `x` lie in `O_E`. -/
theorem mem_M {x : Fin 2 → E} :
    x ∈ M ↔ x 0 ∈ (1 : Submodule OE E) ∧ x 1 ∈ (1 : Submodule OE E) := by
  simp [Submodule.mem_pi, Fin.forall_fin_two]

/-- **`M` is unimodular:** `M^∨ = M`. -/
theorem dualSubmodule_M : H.dualSubmodule σ_mem_one M = M := by
  ext x
  have h1 : (1 : E) ∈ (1 : Submodule OE E) := Submodule.mem_one.mpr ⟨1, map_one _⟩
  have h0 : (0 : E) ∈ (1 : Submodule OE E) := zero_mem _
  rw [LinearMap.mem_dualSubmodule, mem_M]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₀, h₁⟩ y hy ↦ ?_⟩
  · have := h ![1, 0] (mem_M.mpr ⟨h1, h0⟩)
    rwa [H_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one,
      mul_zero, add_zero, σ_mem_one_iff] at this
  · have := h ![0, 1] (mem_M.mpr ⟨h0, h1⟩)
    rwa [H_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one,
      mul_zero, zero_add, σ_mem_one_iff] at this
  · obtain ⟨hy₀, hy₁⟩ := mem_M.mp hy
    exact add_mem (mul_mem_one (σ_mem_one_iff.mpr h₀) hy₀)
      (mul_mem_one (σ_mem_one_iff.mpr h₁) hy₁)

/-- The vector `(1, 1)` of `Z`. -/
abbrev w : Z := ⟨u, Submodule.mem_span_singleton_self u⟩

/-- The vector `(1, 1) / 2` of `Z`. -/
abbrev v : Z := ⟨(1 / 2 : E) • u, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩

/-- The projection `P M = O_E (1, 1) / 2`. -/
theorem map_M : M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE) =
    Submodule.span OE {v} := by
  ext z
  rw [Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := (mem_M.mp hx).imp Submodule.mem_one.mp Submodule.mem_one.mp
    refine ⟨r₀ + r₁, Subtype.ext ?_⟩
    rw [LinearMap.restrictScalars_apply, ← Submodule.projection_apply, projection_apply,
      Submodule.coe_smul_of_tower, ← algebraMap_smul E (r₀ + r₁), smul_smul, map_add, hr₀, hr₁]
    congr 1
    ring
  · rintro ⟨r, rfl⟩
    refine ⟨![algebraMap OE E r, 0], mem_M.mpr ⟨Submodule.mem_one.mpr ⟨r, rfl⟩, zero_mem _⟩,
      Subtype.ext ?_⟩
    rw [LinearMap.restrictScalars_apply, ← Submodule.projection_apply, projection_apply,
      Submodule.coe_smul_of_tower, ← algebraMap_smul E r, smul_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    congr 1
    ring

/-- The intersection `M ∩ Z = O_E (1, 1)`. -/
theorem comap_M : M.comap (Z.subtype.restrictScalars OE) = Submodule.span OE {w} := by
  ext ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    Submodule.mem_span_singleton, mem_M]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    and_self]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    exact ⟨r, Subtype.ext (by rw [Submodule.coe_smul_of_tower, ← algebraMap_smul E r, hr])⟩
  · have := congrArg (fun z : Z ↦ (z : Fin 2 → E) 0) hr
    simp only [Submodule.coe_smul_of_tower, ← algebraMap_smul E r, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, mul_one] at this
    exact Submodule.mem_one.mpr ⟨r, this⟩

/-- **Check: `(P M)^∨ = O_E (1, 1) = M^∨ ∩ Z`**, duals in `Z` being taken for the restricted
form. -/
theorem dualSubmodule_map_M :
    (H.domRestrict₁₂ Z Z).dualSubmodule σ_mem_one
        (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE)) =
      (H.dualSubmodule σ_mem_one M).comap (Z.subtype.restrictScalars OE) ∧
    (H.dualSubmodule σ_mem_one M).comap (Z.subtype.restrictScalars OE) =
      Submodule.span OE {w} := by
  refine ⟨H.dualSubmodule_map_projectionOnto_orthogonalBilin σ_mem_one isCompl_Z M, ?_⟩
  rw [dualSubmodule_M, comap_M]

/-- The value `H(c (1, 1), (1, 1)) = 2 σ(c)`. -/
theorem H_smul_u_u (c : E) : H (c • u) u = 2 * σ c := by
  simp only [H_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one]
  ring

/-- `c (1, 1) ∈ O_E (1, 1) / 2` if and only if `2 c ∈ O_E`. -/
theorem mem_span_v_iff (c : E) (hc : c • u ∈ Z) :
    (⟨c • u, hc⟩ : Z) ∈ Submodule.span OE {v} ↔ 2 * c ∈ (1 : Submodule OE E) := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun z : Z ↦ (z : Fin 2 → E) 0) hr
    simp only [Submodule.coe_smul_of_tower, ← algebraMap_smul E r, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, mul_one] at this
    exact Submodule.mem_one.mpr ⟨r, by rw [← this]; ring⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    refine ⟨r, Subtype.ext ?_⟩
    change r • ((1 / 2 : E) • u) = c • u
    rw [← algebraMap_smul E r, smul_smul, hr]
    congr 1
    ring

/-- **Check: `(M ∩ Z)^∨ = O_E (1, 1) / 2 = P (M^∨)`**, duals in `Z` being taken for the
restricted form. -/
theorem dualSubmodule_comap_M :
    (H.domRestrict₁₂ Z Z).dualSubmodule σ_mem_one (M.comap (Z.subtype.restrictScalars OE)) =
      Submodule.span OE {v} ∧
    (H.dualSubmodule σ_mem_one M).map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE) =
      Submodule.span OE {v} := by
  refine ⟨?_, by rw [dualSubmodule_M, map_M]⟩
  rw [comap_M]
  ext ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [mem_span_v_iff, LinearMap.mem_dualSubmodule]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · have := h w (Submodule.mem_span_singleton_self w)
    rwa [LinearMap.domRestrict₁₂_apply, H_smul_u_u, ← σ_mem_one_iff, map_mul, map_ofNat,
      σ_σ] at this
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.domRestrict₁₂_apply, Submodule.coe_smul_of_tower, ← algebraMap_smul E r,
      map_smul, smul_eq_mul, H_smul_u_u]
    refine mul_mem_one (Submodule.mem_one.mpr ⟨r, rfl⟩) ?_
    rwa [← σ_mem_one_iff, map_mul, map_ofNat, σ_σ]

/-- `a² + a b + b²` is odd unless `a` and `b` are both even. -/
theorem odd_sq_add_mul_add_sq {m n : ℤ} (h : ¬ (Even m ∧ Even n)) :
    Odd (m ^ 2 + m * n + n ^ 2) := by
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even]
  rw [← ZMod.intCast_eq_zero_iff_even, ← ZMod.intCast_eq_zero_iff_even] at h
  push_cast
  generalize (m : ZMod 2) = a at h
  generalize (n : ZMod 2) = b at h
  revert a b
  decide

/-- **`2` is inert in `ℚ(√-3)`:** the ideal `2 O_E` is maximal. If `x ∉ 2 O_E`, its norm
`x σ(x) = m² + m n + n²` (`x = (m + n/2) + (n/2) √-3`) is odd, so `1 ∈ (2, x)`. -/
theorem isMaximal_span_two : (Ideal.span {(2 : OE)}).IsMaximal := by
  have hinj := FaithfulSMul.algebraMap_injective OE E
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h ↦ ?_, fun J x hle hx hxJ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    have hE := congrArg (algebraMap OE E) hr
    rw [map_mul, map_ofNat, map_one, QuadraticAlgebra.ext_iff] at hE
    obtain ⟨⟨m, hm⟩, -⟩ := (mem_one_iff _).mp (Submodule.mem_one.mpr ⟨r, rfl⟩)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hE
    have h2 : (2 * m : ℚ) = 1 := by linarith [hE.1, hE.2]
    have h2' : 2 * m = 1 := by exact_mod_cast h2
    omega
  set X := algebraMap OE E x
  obtain ⟨⟨m, hm⟩, n, hn⟩ := (mem_one_iff X).mp (Submodule.mem_one.mpr ⟨x, rfl⟩)
  by_cases hmn : Even m ∧ Even n
  · obtain ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩ := hmn
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp
      ((mem_one_iff (⟨X.re / 2, X.im / 2⟩ : E)).mpr ⟨⟨m', by push_cast at hm; linarith⟩,
        ⟨n', by push_cast at hn; linarith⟩⟩)
    refine absurd (Ideal.mem_span_singleton'.mpr ⟨y, hinj ?_⟩) hx
    rw [map_mul, hy, map_ofNat]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring
  · obtain ⟨k, hk⟩ := odd_sq_add_mul_add_sq hmn
    obtain ⟨xb, hxb⟩ := Submodule.mem_one.mp (σ_mem_one x)
    have h1 : (1 : OE) = x * xb - 2 * k := hinj <| by
      rw [map_one, map_sub, map_mul, map_mul, hxb, map_ofNat, map_intCast]
      have hk' : ((m : ℚ) ^ 2 + m * n + n ^ 2) = 2 * k + 1 := by exact_mod_cast hk
      rw [← hm, ← hn] at hk'
      ext
      · simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, σ, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star]
        push_cast
        linear_combination -hk'
      · simp only [QuadraticAlgebra.im_one, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, σ, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star]
        ring
    rw [h1]
    exact J.sub_mem (J.mul_mem_right _ hxJ)
      (J.mul_mem_right _ (hle (Ideal.mem_span_singleton_self 2)))

/-- `O_E / 2 O_E` is a simple `O_E`-module: its length is `1`. -/
theorem length_quotient_span_two : length OE (OE ⧸ Ideal.span {(2 : OE)}) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr isMaximal_span_two.out)

/-- `(1, 1) / 2 ≠ 0`. -/
theorem half_u_ne_zero : (1 / 2 : E) • u ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

/-- The image in `E²` of a submodule of `Z`. -/
abbrev toV (N : Submodule OE Z) : Submodule OE (Fin 2 → E) :=
  N.map (Z.subtype.restrictScalars OE)

/-- The image of `O_E (1, 1) / 2` in `E²`. -/
theorem toV_span_v : toV (Submodule.span OE {v}) = Submodule.span OE {(1 / 2 : E) • u} := by
  rw [toV, Submodule.map_span, Set.image_singleton]
  rfl

/-- The image of `O_E (1, 1)` in `E²`. -/
theorem toV_span_w : toV (Submodule.span OE {w}) = Submodule.span OE {u} := by
  rw [toV, Submodule.map_span, Set.image_singleton]
  rfl

/-- `(O_E (1, 1) / 2) / O_E (1, 1) ≅ O_E / 2 O_E` has length `1`. -/
theorem length_quotient_span {P : Submodule OE (Fin 2 → E)}
    (hP : P = Submodule.span OE {(1 / 2 : E) • u}) :
    length OE (P ⧸ (Submodule.span OE {u}).comap P.subtype) = 1 := by
  subst hP
  let e := LinearEquiv.toSpanNonzeroSingleton OE (Fin 2 → E) _ half_u_ne_zero
  have h2 : (2 : OE) • ((1 / 2 : E) • u) = u := by
    rw [← algebraMap_smul E (2 : OE), smul_smul, map_ofNat]
    norm_num
  have he : Submodule.map (e : OE →ₗ[OE] Submodule.span OE {(1 / 2 : E) • u})
      (Ideal.span {(2 : OE)}) =
      (Submodule.span OE {u}).comap (Submodule.span OE {(1 / 2 : E) • u}).subtype := by
    ext ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_span_singleton,
      Submodule.mem_map]
    constructor
    · rintro ⟨s, hs, hse⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      have := congrArg Subtype.val hse
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.toSpanNonzeroSingleton_apply] at this
      refine ⟨a, ?_⟩
      have h' : (a * 2) • ((1 / 2 : E) • u) = r • ((1 / 2 : E) • u) := this
      change a • u = r • ((1 / 2 : E) • u)
      rw [← h', mul_smul, h2]
    · rintro ⟨a, ha⟩
      refine ⟨r, Ideal.mem_span_singleton'.mpr ⟨a, smul_left_injective OE half_u_ne_zero ?_⟩,
        Subtype.ext ?_⟩
      · change (a * 2) • ((1 / 2 : E) • u) = r • ((1 / 2 : E) • u)
        rw [mul_smul, h2, ha]
      · rw [LinearEquiv.coe_toLinearMap, LinearEquiv.toSpanNonzeroSingleton_apply]
  rw [← (Submodule.Quotient.equiv _ _ e he).length_eq]
  exact length_quotient_span_two

/-- **Check: the dual index at `2`.** Inside `P M = O_E (1, 1) / 2`, the intersection
`P M ∩ (P M)^∨ = O_E (1, 1)` has colength `1`: the quotient is `O_E / 2 O_E`. (The lattices of
`Z` are viewed in `E²`.) -/
theorem length_quotient_dualSubmodule_map_M :
    length OE (toV (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE)) ⧸
      (toV ((H.domRestrict₁₂ Z Z).dualSubmodule σ_mem_one
        (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE)))).comap
          (toV (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE))).subtype) = 1 := by
  rw [dualSubmodule_map_M.1, dualSubmodule_map_M.2, toV_span_w]
  exact length_quotient_span (by rw [map_M, toV_span_v])

/-- **Check: the bound on the dual index is attained.** With `𝔞 = O_E`, the bound
`length (P M / (P M ∩ (P M)^∨)) ≤ length (P M / (M ∩ Z)) + dim Z · v(𝔞)` reads `1 ≤ 1 + 0`:
`P M / (M ∩ Z)` also has length `1`. -/
theorem length_quotient_comap_M :
    length OE (toV (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE)) ⧸
      (toV (M.comap (Z.subtype.restrictScalars OE))).comap
        (toV (M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE))).subtype) = 1 := by
  rw [comap_M, toV_span_w]
  exact length_quotient_span (by rw [map_M, toV_span_v])

end TauCeti.EisensteinDualLatticeExamples
