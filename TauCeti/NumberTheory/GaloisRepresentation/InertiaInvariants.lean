/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.RepresentationTheory.BaseChange.Invariants
public import TauCeti.RepresentationTheory.BaseChange.Noetherian
public import TauCeti.RepresentationTheory.BaseChange.OfGL

/-!
# Inertia invariants of a matrix representation

Let a group `G` act on a ring `R`, let `Q` be an ideal of `R` and let `I_Q = Q.inertia G` be its
inertia subgroup, the elements acting trivially on `R / Q`. For the absolute Galois group of `ℚ`
acting on the algebraic integers and a prime `Q` above `ℓ`, this is the inertia group at `Q`. For
a representation `ρ : G →* GL_n(A)` over a commutative ring `A`, the **inertia invariants**
`ρ.inertiaInvariants Q` are the submodule `(A^n)^{I_Q}` of vectors fixed by every `ρ(g)` with
`g ∈ I_Q`, that is, the intersection of the kernels of `ρ(g) - 1`.

Over a coefficient ring that is not a field the submodule itself, not only its rank, is the
relevant datum. In minimality conditions for deformations of a two-dimensional Galois
representation at a ramified prime with reducible local residual representation, one asks the
inertia invariants of a lift to be a free rank-one direct summand of `A^2` (Calegari–Geraghty,
*Modularity lifting beyond the Taylor–Wiles method*, Invent. Math. 211 (2018), Definition 3.1).
Over `A = ℤ/9` with inertia acting through `diag(4, 1)` the membership criterion
`MonoidHom.mem_inertiaInvariants_iff_of_forall_eq_diagonal` computes the invariants as
`3A e₁ ⊕ A e₂`, which is not of that form.

## Main definitions

* `MonoidHom.inertiaInvariants ρ Q`: the submodule of `A^n` fixed by `ρ(I_Q)`, defined as the
  invariants of the restriction of `Representation.ofGL ρ` to `I_Q`.
* `MonoidHom.inertiaInvariantsBaseChangeMap`: the comparison map from the scalar extension of the
  inertia invariants to the inertia invariants of `ρ` with its entries mapped to an `A`-algebra.

## Main results

* `MonoidHom.mem_inertiaInvariants`, `MonoidHom.inertiaInvariants_eq_iInf_ker`: membership means
  that every inertia element fixes the vector; equivalently the inertia invariants are the
  intersection of the kernels of `ρ(g) - 1`.
* `MonoidHom.inertiaInvariants_eq_top_iff`: the inertia invariants are everything exactly when
  inertia acts trivially.
* `MonoidHom.inertiaInvariants_smul`, `MonoidHom.inertiaInvariants_conj`: replacing `Q` by a
  conjugate `σ • Q`, or conjugating `ρ` by a matrix `M`, transports the inertia invariants by
  `ρ(σ)`, respectively by `M`.
* `MonoidHom.inertiaInvariantsBaseChangeMap_injective`,
  `MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing`,
  `MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_free`: the comparison map is injective
  for flat coefficient extensions, and bijective for flat extensions of a Noetherian ring and for
  free extensions. Without flatness it need not be surjective: for `A = ℤ`, `n = 1` and inertia
  acting by `-1` the invariants vanish, while after reduction modulo `2` they are everything.
* `MonoidHom.mem_inertiaInvariants_iff_of_forall_eq_diagonal`,
  `MonoidHom.inertiaInvariants_eq_span_single_one`: if inertia acts through diagonal matrices
  `diag(χ, 1)` and `χ(g₀) - 1` is a unit for some inertia element `g₀`, the inertia invariants are
  the line `A e₂`.
-/

public section

open Matrix Pointwise TensorProduct

namespace MonoidHom

variable {G R : Type*} [Group G] [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Type*} [CommRing A]

section MulAction

variable [MulAction G R]

/-- The **inertia invariants** of `ρ : G →* GL_n(A)` at an ideal `Q` of a ring `R` on which `G`
acts: the submodule of `A^n` of vectors fixed by `ρ(g)` for every `g` in the inertia subgroup
`Q.inertia G`. It is the invariant submodule of the restriction of `Representation.ofGL ρ` to the
inertia subgroup. -/
noncomputable def inertiaInvariants (ρ : G →* GL n A) (Q : Ideal R) : Submodule A (n → A) :=
  (Representation.ofGL (ρ.comp (Q.inertia G).subtype)).invariants

/-- A vector is an inertia invariant exactly when every element of the inertia subgroup fixes
it. -/
@[simp]
theorem mem_inertiaInvariants {ρ : G →* GL n A} {Q : Ideal R} {v : n → A} :
    v ∈ ρ.inertiaInvariants Q ↔ ∀ g ∈ Q.inertia G, (ρ g : Matrix n n A) *ᵥ v = v := by
  simp [inertiaInvariants, Representation.mem_invariants]

/-- **The inertia invariants are everything exactly when inertia acts trivially.** -/
theorem inertiaInvariants_eq_top_iff {ρ : G →* GL n A} {Q : Ideal R} :
    ρ.inertiaInvariants Q = ⊤ ↔ Q.inertia G ≤ ρ.ker := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ eq_top_iff.2 fun v _ ↦ mem_inertiaInvariants.2 fun g hg ↦ ?_⟩
  · have hv : ∀ v, (ρ g : Matrix n n A) *ᵥ v = v := fun v ↦
      mem_inertiaInvariants.1 (h ▸ Submodule.mem_top) g hg
    rw [mem_ker, Units.ext_iff, Units.val_one]
    refine Matrix.ext fun i j ↦ ?_
    simpa [Matrix.one_apply, Pi.single_apply] using congrFun (hv (Pi.single j 1)) i
  · simp [mem_ker.1 (h hg)]

/-- **Conjugating the representation transports the inertia invariants.** Conjugating `ρ` by an
invertible matrix `M` moves the inertia invariants by `M`. -/
theorem inertiaInvariants_conj (ρ : G →* GL n A) (Q : Ideal R) (M : GL n A) :
    ((MulAut.conj M : GL n A →* GL n A).comp ρ).inertiaInvariants Q =
      (ρ.inertiaInvariants Q).map (mulVecLin (M : Matrix n n A)) := by
  -- Multiplying by `M` is inverted by multiplying by `M⁻¹`.
  have key : ∀ x y : n → A, (M : Matrix n n A) *ᵥ x = y ↔ x = (↑M⁻¹ : Matrix n n A) *ᵥ y :=
    fun x y ↦ ⟨fun h ↦ by simp [← h, mulVec_mulVec], fun h ↦ by simp [h, mulVec_mulVec]⟩
  ext v
  simp only [Submodule.mem_map, mulVecLin_apply, key, exists_eq_right, mem_inertiaInvariants]
  refine forall₂_congr fun g _ ↦ ?_
  simp only [comp_apply, coe_ofClass, MulAut.conj_apply, Units.val_mul, ← mulVec_mulVec]
  rw [key]

/-- The inertia invariants are the intersection over the inertia subgroup of the kernels of
`ρ(g) - 1`. -/
theorem inertiaInvariants_eq_iInf_ker (ρ : G →* GL n A) (Q : Ideal R) :
    ρ.inertiaInvariants Q =
      ⨅ g : Q.inertia G, LinearMap.ker (mulVecLin (ρ g : Matrix n n A) - LinearMap.id) := by
  ext v
  simp [Submodule.mem_iInf, sub_eq_zero]

/-- If inertia acts through diagonal matrices `diag(d g)`, a vector `v` is an inertia invariant
exactly when `d g i * v i = v i` for every inertia element `g` and every index `i`. -/
theorem mem_inertiaInvariants_iff_of_forall_eq_diagonal {ρ : G →* GL n A} {Q : Ideal R}
    {d : G → n → A} (hρ : ∀ g ∈ Q.inertia G, (ρ g : Matrix n n A) = diagonal (d g))
    {v : n → A} : v ∈ ρ.inertiaInvariants Q ↔ ∀ g ∈ Q.inertia G, ∀ i, d g i * v i = v i := by
  rw [mem_inertiaInvariants]
  refine forall₂_congr fun g hg ↦ ?_
  rw [hρ g hg, funext_iff]
  simp [mulVec_diagonal]

/-- **Inertia acting through `diag(χ, 1)` with a unit `χ(g₀) - 1` fixes exactly the line `A e₂`.**
If every inertia element acts by a diagonal matrix `diag(χ g, 1)` and `χ g₀ - 1` is a unit for one
inertia element `g₀`, the inertia invariants are the free rank-one direct summand spanned by the
second basis vector. -/
theorem inertiaInvariants_eq_span_single_one {ρ : G →* GL (Fin 2) A} {Q : Ideal R}
    {χ : G → A} (hρ : ∀ g ∈ Q.inertia G, (ρ g : Matrix (Fin 2) (Fin 2) A) = diagonal ![χ g, 1])
    {g₀ : G} (hg₀ : g₀ ∈ Q.inertia G) (hu : IsUnit (χ g₀ - 1)) :
    ρ.inertiaInvariants Q = A ∙ Pi.single 1 1 := by
  ext v
  rw [mem_inertiaInvariants_iff_of_forall_eq_diagonal hρ, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₀ : (χ g₀ - 1) * v 0 = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      simpa using h g₀ hg₀ 0
    refine ⟨v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [(hu.mul_right_eq_zero).1 h₀]
    · simp
  · rintro ⟨a, rfl⟩ g _ i
    fin_cases i <;> simp

section BaseChange

variable (B : Type*) [CommRing B] [Algebra A B]

/-- The **coefficient-change comparison map** of the inertia invariants: for an `A`-algebra `B`,
the `B`-linear map from the scalar extension `B ⊗_A (A^n)^{I_Q}` of the inertia invariants of `ρ`
to the inertia invariants of `ρ` with its entries mapped to `B`, sending `b ⊗ v` to the vector
with entries `v i • b` (`MonoidHom.coe_inertiaInvariantsBaseChangeMap_tmul`). It is injective for
flat `B` and bijective under the further hypotheses of
`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing` and
`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_free`. -/
noncomputable def inertiaInvariantsBaseChangeMap (ρ : G →* GL n A) (Q : Ideal R) :
    B ⊗[A] ρ.inertiaInvariants Q →ₗ[B]
      ((GeneralLinearGroup.map (algebraMap A B)).comp ρ).inertiaInvariants Q :=
  ((Representation.baseChangeOfGLEquiv (ρ.comp (Q.inertia G).subtype)).invariantsLinearEquiv.trans
      (LinearEquiv.ofEq _ (((GeneralLinearGroup.map (algebraMap A B)).comp ρ).inertiaInvariants Q)
        (by rw [inertiaInvariants, comp_assoc]))).toLinearMap ∘ₗ
    (Representation.ofGL (ρ.comp (Q.inertia G).subtype)).invariantsBaseChangeMap ∘ₗ
    (LinearEquiv.baseChange A B _ _
      (LinearEquiv.ofEq (ρ.inertiaInvariants Q) _ (by rw [inertiaInvariants]))).toLinearMap

/-- The comparison map sends `b ⊗ v` to the vector with entries `v i • b`. -/
@[simp]
theorem coe_inertiaInvariantsBaseChangeMap_tmul (ρ : G →* GL n A) (Q : Ideal R) (b : B)
    (v : ρ.inertiaInvariants Q) :
    (ρ.inertiaInvariantsBaseChangeMap B Q (b ⊗ₜ v) : n → B) = fun i ↦ (v : n → A) i • b := by
  simp [inertiaInvariantsBaseChangeMap]

/-- The comparison map is bijective exactly when the comparison map of invariants for the
restriction of `Representation.ofGL ρ` to the inertia subgroup is. -/
private theorem inertiaInvariantsBaseChangeMap_bijective_iff (ρ : G →* GL n A) (Q : Ideal R) :
    Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) ↔ Function.Bijective
      ((Representation.ofGL (ρ.comp (Q.inertia G).subtype)).invariantsBaseChangeMap (A := B)) := by
  simp only [inertiaInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  rw [(LinearEquiv.bijective _).of_comp_iff', Function.Bijective.of_comp_iff _
    (LinearEquiv.bijective _)]

/-- **The comparison map is injective for flat coefficients.** -/
theorem inertiaInvariantsBaseChangeMap_injective [Module.Flat A B] (ρ : G →* GL n A)
    (Q : Ideal R) : Function.Injective (ρ.inertiaInvariantsBaseChangeMap B Q) := by
  simp only [inertiaInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp
    ((Representation.invariantsBaseChangeMap_injective _).comp (LinearEquiv.injective _))

/-- **Inertia invariants commute with flat extension of a Noetherian coefficient ring.** The
inertia subgroup need not be finitely generated: finitely many of its elements already cut out the
invariants (`Representation.exists_finset_mem_invariants_iff`). -/
theorem inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing [IsNoetherianRing A]
    [Module.Flat A B] (ρ : G →* GL n A) (Q : Ideal R) :
    Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) :=
  (inertiaInvariantsBaseChangeMap_bijective_iff B ρ Q).2
    (Representation.invariantsBaseChangeMap_bijective_of_isNoetherian _)

/-- **Inertia invariants commute with free coefficient extension**, with no finiteness
hypothesis on `A`. -/
theorem inertiaInvariantsBaseChangeMap_bijective_of_free [Module.Free A B] (ρ : G →* GL n A)
    (Q : Ideal R) : Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) :=
  (inertiaInvariantsBaseChangeMap_bijective_iff B ρ Q).2
    (Representation.invariantsBaseChangeMap_bijective_of_free _)

end BaseChange

end MulAction

/-- **Conjugating the prime transports the inertia invariants.** The inertia invariants at the
conjugate ideal `σ • Q` are the image under `ρ(σ)` of the inertia invariants at `Q`, since the
inertia subgroup of `σ • Q` is `σ (Q.inertia G) σ⁻¹` (`Ideal.inertia_smul`). -/
theorem inertiaInvariants_smul [MulSemiringAction G R] (ρ : G →* GL n A) (σ : G) (Q : Ideal R) :
    ρ.inertiaInvariants (σ • Q) =
      (ρ.inertiaInvariants Q).map (mulVecLin (ρ σ : Matrix n n A)) := by
  rw [← inertiaInvariants_conj]
  ext v
  simp only [mem_inertiaInvariants, Ideal.inertia_smul, Subgroup.map_equiv_eq_comap_symm,
    Subgroup.mem_comap, comp_apply, coe_ofClass, MulAut.conj_apply, MulAut.conj_symm_apply,
    ← map_inv, ← map_mul]
  constructor
  · intro h g hg
    simpa [mul_assoc] using h (σ * g * σ⁻¹) (by simpa [mul_assoc] using hg)
  · intro h g hg
    simpa [mul_assoc] using h (σ⁻¹ * g * σ) hg

end MonoidHom
