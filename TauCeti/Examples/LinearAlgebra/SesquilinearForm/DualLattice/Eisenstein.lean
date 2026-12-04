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
public import TauCeti.NumberTheory.NumberField.Quadratic.Prime.Decomposition
import TauCeti.Algebra.Squarefree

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
  (`X² - X + 1` has no root modulo `2`);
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

/-- `-3` is squarefree. -/
theorem squarefree_neg_three : Squarefree (-3 : ℤ) :=
  Int.prime_three.squarefree.neg

/-- The conjugation `σ` of `E`. -/
abbrev σ : E →+* E := starRingEnd E

/-- `σ` maps `O_E` into itself. -/
theorem σ_mem_one (r : OE) : σ (algebraMap OE E r) ∈ (1 : Submodule OE E) :=
  Submodule.mem_one.mpr ⟨RingOfIntegers.mapRingHom σ r, RingOfIntegers.mapRingHom_apply σ r⟩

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

/-- `x ∈ O_E` if and only if `σ x ∈ O_E`. -/
theorem σ_mem_one_iff {x : E} : σ x ∈ (1 : Submodule OE E) ↔ x ∈ (1 : Submodule OE E) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    simpa [hr, starRingEnd_self_apply] using σ_mem_one r
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp h
    exact σ_mem_one r

/-- `2 σ(c) ∈ O_E` if and only if `2 c ∈ O_E`. -/
theorem two_mul_σ_mem_one_iff {c : E} :
    2 * σ c ∈ (1 : Submodule OE E) ↔ 2 * c ∈ (1 : Submodule OE E) := by
  rw [← σ_mem_one_iff, map_mul, map_ofNat, starRingEnd_self_apply]

/-- `O_E` is closed under products. -/
theorem mul_mem_one {x y : E} (hx : x ∈ (1 : Submodule OE E)) (hy : y ∈ (1 : Submodule OE E)) :
    x * y ∈ (1 : Submodule OE E) := by
  simpa using Submodule.mul_mem_mul hx hy

/-- The vector `(1, 1)` of `E²`. -/
abbrev u : Fin 2 → E := ![1, 1]

/-- Both coordinates of `c (1, 1)` are `c`. -/
theorem smul_u_apply (c : E) (i : Fin 2) : (c • u) i = c := by
  fin_cases i <;> simp

/-- `c (1, 1)` determines `c`. -/
theorem smul_u_inj {a b : E} : a • u = b • u ↔ a = b :=
  ⟨fun h ↦ by simpa only [smul_u_apply] using congrFun h 0, fun h ↦ by rw [h]⟩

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
    simp only [smul_u_apply] at h
    have hc : c = 0 := by
      have : (2 : E) * c = 0 := by rw [two_mul, h]
      simpa using this
    rw [hc, zero_smul]
  · refine Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦
      ⟨((x 0 + x 1) / 2) • u, x - ((x 0 + x 1) / 2) • u,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, mem_orthogonalBilin_Z.mpr ?_, by abel⟩
    simp only [Pi.sub_apply, smul_u_apply]
    ring

/-- The projection onto `Z` along `Z^⊥` is `P x = ((x₀ + x₁) / 2) (1, 1)`. -/
theorem projection_apply (x : Fin 2 → E) :
    Z.projection _ isCompl_Z x = ((x 0 + x 1) / 2) • u :=
  Submodule.projection_apply_eq_of_mem_of_sub_mem isCompl_Z
    (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) (mem_orthogonalBilin_Z.mpr (by
      simp only [Pi.sub_apply, smul_u_apply]
      ring))

/-- The projection `P x = ((x₀ + x₁) / 2) (1, 1)`, as a vector of `E²`. -/
theorem coe_projectionOnto_apply (x : Fin 2 → E) :
    (Z.projectionOnto _ isCompl_Z x : Fin 2 → E) = ((x 0 + x 1) / 2) • u := by
  rw [← Submodule.projection_apply, projection_apply]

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
  · simpa only [H_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      σ_mem_one_iff] using h ![1, 0] (mem_M.mpr ⟨h1, h0⟩)
  · simpa only [H_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add,
      σ_mem_one_iff] using h ![0, 1] (mem_M.mpr ⟨h0, h1⟩)
  · obtain ⟨hy₀, hy₁⟩ := mem_M.mp hy
    exact add_mem (mul_mem_one (σ_mem_one_iff.mpr h₀) hy₀)
      (mul_mem_one (σ_mem_one_iff.mpr h₁) hy₁)

/-- The vector `(1, 1)` of `Z`. -/
abbrev w : Z := ⟨u, Submodule.mem_span_singleton_self u⟩

/-- The vector `(1, 1) / 2` of `Z`. -/
abbrev v : Z := ⟨(1 / 2 : E) • u, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩

/-- `r (1, 1)`, for `r ∈ O_E`, as a vector of `E²`. -/
theorem coe_smul_w (r : OE) : ((r • w : Z) : Fin 2 → E) = algebraMap OE E r • u := by
  rw [Submodule.coe_smul_of_tower, algebraMap_smul]

/-- `r ((1, 1) / 2) = (r / 2) (1, 1)` as a vector of `E²`, for `r ∈ O_E`. -/
theorem coe_smul_v (r : OE) : ((r • v : Z) : Fin 2 → E) = (algebraMap OE E r / 2) • u := by
  rw [Submodule.coe_smul_of_tower, ← algebraMap_smul E r, smul_smul, mul_one_div]

/-- The projection `P M = O_E (1, 1) / 2`. -/
theorem map_M : M.map ((Z.projectionOnto _ isCompl_Z).restrictScalars OE) =
    Submodule.span OE {v} := by
  ext z
  rw [Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := (mem_M.mp hx).imp Submodule.mem_one.mp Submodule.mem_one.mp
    refine ⟨r₀ + r₁, Subtype.ext ?_⟩
    rw [LinearMap.restrictScalars_apply, coe_projectionOnto_apply, coe_smul_v, map_add, hr₀, hr₁]
  · rintro ⟨r, rfl⟩
    refine ⟨![algebraMap OE E r, 0], mem_M.mpr ⟨Submodule.mem_one.mpr ⟨r, rfl⟩, zero_mem _⟩,
      Subtype.ext ?_⟩
    rw [LinearMap.restrictScalars_apply, coe_projectionOnto_apply, coe_smul_v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]

/-- The intersection `M ∩ Z = O_E (1, 1)`. -/
theorem comap_M : M.comap (Z.subtype.restrictScalars OE) = Submodule.span OE {w} := by
  ext ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    Submodule.coe_mk, Submodule.mem_span_singleton, mem_M, smul_u_apply, smul_u_apply, and_self]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    exact ⟨r, Subtype.ext (by rw [coe_smul_w, hr])⟩
  · exact Submodule.mem_one.mpr ⟨r, smul_u_inj.mp (by rw [← coe_smul_w, hr])⟩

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
  simp only [H_apply, smul_u_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  ring

/-- `c (1, 1) ∈ O_E (1, 1) / 2` if and only if `2 c ∈ O_E`. -/
theorem mem_span_v_iff (c : E) (hc : c • u ∈ Z) :
    (⟨c • u, hc⟩ : Z) ∈ Submodule.span OE {v} ↔ 2 * c ∈ (1 : Submodule OE E) := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := smul_u_inj.mp ((coe_smul_v r).symm.trans (Subtype.ext_iff.mp hr))
    exact Submodule.mem_one.mpr ⟨r, by rw [← this, mul_div_cancel₀ _ two_ne_zero]⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    refine ⟨r, Subtype.ext ?_⟩
    rw [coe_smul_v, hr, mul_div_cancel_left₀ c two_ne_zero]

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
    rwa [LinearMap.domRestrict₁₂_apply, H_smul_u_u, two_mul_σ_mem_one_iff] at this
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.domRestrict₁₂_apply, coe_smul_w, map_smul, smul_eq_mul, H_smul_u_u]
    exact mul_mem_one (Submodule.mem_one.mpr ⟨r, rfl⟩) (two_mul_σ_mem_one_iff.mpr h)

/-- **`2` is inert in `ℚ(√-3)`:** the ideal `2 O_E` is maximal, because `X² - X + 1` has no root
modulo `2`. -/
theorem isMaximal_span_two : (Ideal.span {(2 : OE)}).IsMaximal := by
  have h := (isMaximal_span_natCast_iff_of_mod_four_eq_one (p := 2) squarefree_neg_three
    (by decide)).mpr fun r ↦ by
      rw [show r ^ 2 - r - (-3 - 1) / 4 = r * (r - 1) + 1 by ring]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self r
      omega
  exact_mod_cast h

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
  rw [toV, Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply]

/-- The image of `O_E (1, 1)` in `E²`. -/
theorem toV_span_w : toV (Submodule.span OE {w}) = Submodule.span OE {u} := by
  rw [toV, Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply]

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
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_mk,
      Submodule.mem_span_singleton, Submodule.mem_map]
    constructor
    · rintro ⟨s, hs, hse⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.toSpanNonzeroSingleton_apply,
        Subtype.mk.injEq] at hse
      exact ⟨a, by rw [← hse, mul_smul, h2]⟩
    · rintro ⟨a, ha⟩
      refine ⟨r, Ideal.mem_span_singleton'.mpr ⟨a, smul_left_injective OE half_u_ne_zero ?_⟩,
        Subtype.ext ?_⟩
      · beta_reduce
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
