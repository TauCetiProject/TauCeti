/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Map
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Product

/-!
# The relative Harish-Chandra homomorphism of a parabolic decomposition

Let `L = A ⊕ B` be a Lie algebra over a commutative ring `R` which is the direct sum of two
subalgebras, and let `q : B → M` be a homomorphism of Lie algebras. In the main example `A` is the
nilradical `𝔫` of a parabolic subalgebra of a reductive Lie algebra, `B = 𝔪 ⊕ 𝔫⁻` is the opposite
parabolic subalgebra and `q` is its projection onto the Levi factor `𝔪`. Suppose that `A` and `B`
are free `R`-modules, which is automatic over a field. The decomposition `U(A) ⊗ U(B) ≃ U(L)` then
gives a linear projection

`parabolicProjection : U(L) → U(M)`,   `a b ↦ ε(a) U(q)(b)`.

It is not multiplicative. Suppose that every element of `M` lifts to an element of `B` which
normalizes `A`, as the elements of the Levi factor do. Then the projection restricts to a
homomorphism of algebras between the centres, the **relative Harish-Chandra homomorphism**

`parabolicCenterHom : Z(U(L)) → Z(U(M))`.

Its leading term for the PBW filtrations is the map `S(L) → S(M)` induced by the linear map `L → M`
which is `q` on `B` and zero on `A`. Over a `ℚ`-algebra, together with symmetrization this compares
the relative Harish-Chandra homomorphism with a homomorphism of rings of invariants
`S(L)^L → S(M)^M`.

No `ρ`-shift is made. For a split semisimple Lie algebra `L = 𝔫⁻ ⊕ 𝔟` and the projection
`𝔟 → H` of a Borel subalgebra onto the Cartan subalgebra, `parabolicProjection` is
`TauCeti.cartanProjection`, and `parabolicCenterHom` is `TauCeti.hcProjection` read in `U(H)`.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.parabolicProjection`: the projection `U(L) → U(M)`.
* `TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom`: the relative Harish-Chandra
  homomorphism `Z(U(L)) → Z(U(M))`.
* `TauCeti.UniversalEnvelopingAlgebra.parabolicSymbolMap`: the linear map `L → M` which is `q` on
  `B` and zero on `A`.
* `TauCeti.UniversalEnvelopingAlgebra.parabolicInvariantsHom`: the homomorphism
  `S(L)^L → S(M)^M` which it induces.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.apply_map_incl_parabolicProjection_id`: `u` is congruent
  modulo `A U(L)` to its component in `U(B)`.
* `TauCeti.UniversalEnvelopingAlgebra.parabolicProjection_mem_center`: the projection maps the
  centre into the centre.
* `TauCeti.UniversalEnvelopingAlgebra.parabolicProjection_mem_pbwFiltration` and
  `parabolicProjection_pbwSymmetrizationMap_sub_mem_pbwFiltrationPrevious`: the projection preserves
  the PBW degree, and its leading term is the symbol map.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §7.4, for the Harish-Chandra homomorphism.
* W. Casselman and M. S. Osborne, *The `𝔫`-cohomology of representations with an infinitesimal
  character*, Compositio Math. 31 (1975), for the homomorphism relative to a parabolic subalgebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.LieSubalgebra (mulEquiv mulEquiv_symm_mul linearMap_ext_mul coe_incl)

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
  {A B : LieSubalgebra R L} (hAB : IsCompl A.toSubmodule B.toSubmodule) (q : B →ₗ⁅R⁆ M)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => _root_.UniversalEnvelopingAlgebra R
local notation "ιᵤ" => _root_.UniversalEnvelopingAlgebra.ι R

/-! ### The symbol map -/

/-- The linear map `L = A ⊕ B → M` which is `q` on `B` and vanishes on `A`. -/
noncomputable def parabolicSymbolMap : L →ₗ[R] M :=
  q.toLinearMap ∘ₗ B.toSubmodule.projectionOnto A.toSubmodule hAB.symm

/-- The symbol map is `q` on `B`. -/
@[simp]
theorem parabolicSymbolMap_coe (b : B) : parabolicSymbolMap hAB q b = q b := by
  have := B.toSubmodule.projectionOnto_apply_left hAB.symm b
  simp [parabolicSymbolMap, this]

/-- The symbol map vanishes on `A`. -/
theorem parabolicSymbolMap_of_mem {x : L} (hx : x ∈ A) : parabolicSymbolMap hAB q x = 0 := by
  have h : B.toSubmodule.projectionOnto A.toSubmodule hAB.symm x = 0 :=
    B.toSubmodule.projectionOnto_apply_right hAB.symm ⟨x, hx⟩
  rw [parabolicSymbolMap, LinearMap.comp_apply, h, map_zero]

/-- The symbol map intertwines the bracket with an element `b` of `B` which normalizes `A` and the
bracket with its image in `M`. -/
theorem parabolicSymbolMap_lie {b : B} (hb : ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) (x : L) :
    parabolicSymbolMap hAB q ⁅(b : L), x⁆ = ⁅q b, parabolicSymbolMap hAB q x⁆ := by
  obtain ⟨a, c, ha, hc, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hAB.codisjoint x
  have h := parabolicSymbolMap_coe hAB q ⟨c, hc⟩
  have h' := parabolicSymbolMap_coe hAB q ⁅b, ⟨c, hc⟩⁆
  rw [LieSubalgebra.coe_bracket, LieHom.map_lie, ← h] at h'
  rw [lie_add, map_add, map_add, parabolicSymbolMap_of_mem hAB q (hb a ha),
    parabolicSymbolMap_of_mem hAB q ha, h', zero_add, zero_add]

section Projection

variable [Module.Free R A] [Module.Free R B]

/-- **The projection attached to a parabolic decomposition.** Let `L = A ⊕ B` with `A` and `B`
subalgebras which are free modules, and let `q : B → M` be a Lie algebra homomorphism. The
projection `U(L) → U(M)` writes an element through the decomposition `U(A) ⊗ U(B) ≃ U(L)`, applies
the augmentation to the factor in `U(A)` and `U(q)` to the factor in `U(B)`, so that
`a b ↦ ε(a) U(q)(b)`
(`TauCeti.UniversalEnvelopingAlgebra.parabolicProjection_map_incl_mul_map_incl`). -/
noncomputable def parabolicProjection : U L →ₗ[R] U M :=
  (map R q).toLinearMap ∘ₗ (TensorProduct.lid R (U B)).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R)).rTensor (U B) ∘ₗ (mulEquiv A B hAB).symm.toLinearMap

/-- The projection of an ordered product `a b` is `ε(a) U(q)(b)`. -/
@[simp]
theorem parabolicProjection_map_incl_mul_map_incl (a : U A) (b : U B) :
    parabolicProjection hAB q (map R A.incl a * map R B.incl b) =
      Coalgebra.counit (R := R) a • map R q b := by
  simp [parabolicProjection]

/-- On `U(B)` the projection is the algebra homomorphism `U(q)`. -/
@[simp]
theorem parabolicProjection_map_incl (b : U B) :
    parabolicProjection hAB q (map R B.incl b) = map R q b := by
  simpa using parabolicProjection_map_incl_mul_map_incl hAB q 1 b

/-- The projection fixes the scalars. -/
@[simp]
theorem parabolicProjection_algebraMap (r : R) :
    parabolicProjection hAB q (algebraMap R (U L) r) = algebraMap R (U M) r := by
  rw [← AlgHom.commutes (map R B.incl) r, parabolicProjection_map_incl, AlgHom.commutes]

/-- The projection sends `1` to `1`. -/
@[simp]
theorem parabolicProjection_one : parabolicProjection hAB q 1 = 1 := by
  simpa using parabolicProjection_algebraMap hAB q 1

/-- A generator from `A` on the left is killed by the projection. -/
theorem parabolicProjection_ι_mul_of_mem {x : L} (hx : x ∈ A) (u : U L) :
    parabolicProjection hAB q (ιᵤ x * u) = 0 := by
  have key : parabolicProjection hAB q ∘ₗ LinearMap.mulLeft R (ιᵤ x) = 0 := by
    refine linearMap_ext_mul A B hAB fun a b ↦ ?_
    have hι : ιᵤ x = map R A.incl (ιᵤ (⟨x, hx⟩ : A)) := by rw [map_ι, coe_incl]
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, hι, ← map_mul,
      parabolicProjection_map_incl_mul_map_incl]
    simp
  simpa using LinearMap.congr_fun key u

/-- The projection is linear for the right multiplications by `U(B)`. -/
theorem parabolicProjection_mul_map_incl (u : U L) (b : U B) :
    parabolicProjection hAB q (u * map R B.incl b) = parabolicProjection hAB q u * map R q b := by
  have key : parabolicProjection hAB q ∘ₗ LinearMap.mulRight R (map R B.incl b) =
      LinearMap.mulRight R (map R q b) ∘ₗ parabolicProjection hAB q := by
    refine linearMap_ext_mul A B hAB fun a b' ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, ← map_mul,
      parabolicProjection_map_incl_mul_map_incl]
    simp
  simpa using LinearMap.congr_fun key u

/-- A generator `b` of `B` on the right passes through the projection. -/
theorem parabolicProjection_mul_ι_coe (u : U L) (b : B) :
    parabolicProjection hAB q (u * ιᵤ (b : L)) = parabolicProjection hAB q u * ιᵤ (q b) := by
  simpa only [map_ι, coe_incl] using parabolicProjection_mul_map_incl hAB q u (ιᵤ b)

/-- **Reduction modulo `A U(L)`.** A linear map on `U(L)` which vanishes on `A U(L)` takes the same
value at `u` and at the component of `u` in `U(B)`. -/
theorem apply_map_incl_parabolicProjection_id {P : Type*} [AddCommMonoid P] [Module R P]
    (f : U L →ₗ[R] P) (hf : ∀ x ∈ A, ∀ u, f (ιᵤ x * u) = 0) (u : U L) :
    f (map R B.incl (parabolicProjection hAB LieHom.id u)) = f u := by
  have key : f ∘ₗ (map R B.incl).toLinearMap ∘ₗ parabolicProjection hAB LieHom.id = f := by
    refine linearMap_ext_mul A B hAB fun a b ↦ ?_
    have h (a : U A) (u : U L) : f (map R A.incl a * u) = Coalgebra.counit (R := R) a • f u := by
      induction a using induction_ι generalizing u with
      | ι x => simpa using hf x x.property u
      | algebraMap r => simp [← Algebra.smul_def, ← Bialgebra.counitAlgHom_apply]
      | add a b ha hb => simp [add_mul, add_smul, ha, hb]
      | mul a b ha hb => simp [mul_assoc, ha, hb, mul_smul]
    simp [h, map_id]
  exact LinearMap.congr_fun key u

/-- The projection for `q` is the component in `U(B)` followed by `U(q)`. -/
theorem map_parabolicProjection_id (u : U L) :
    map R q (parabolicProjection hAB LieHom.id u) = parabolicProjection hAB q u := by
  have := linearMap_ext_mul A B hAB
    (f := (map R q).toLinearMap ∘ₗ parabolicProjection hAB LieHom.id)
    (g := parabolicProjection hAB q) fun a b ↦ by simp [map_id]
  exact LinearMap.congr_fun this u

/-- On a generator the projection is the symbol map. -/
-- `simp`-normal form is `parabolicProjection_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem parabolicProjection_ι (x : L) :
    parabolicProjection hAB q (ιᵤ x) = ιᵤ (parabolicSymbolMap hAB q x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hAB.codisjoint x
  have h := parabolicProjection_ι_mul_of_mem hAB q ha 1
  have h' := parabolicProjection_map_incl hAB q (ιᵤ (⟨b, hb⟩ : B))
  rw [mul_one] at h
  rw [map_ι, map_ι, coe_incl, ← parabolicSymbolMap_coe hAB q] at h'
  rw [map_add, map_add, map_add, h, h', parabolicSymbolMap_of_mem hAB q ha, zero_add, zero_add]

/-- The `simp`-normal form of `parabolicProjection_ι`, stated for the canonical generators as `simp`
writes them: `ι R x` unfolds to `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem parabolicProjection_ι' (x : L) :
    parabolicProjection hAB q (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L
      (TensorAlgebra.ι R x)) =
      _root_.UniversalEnvelopingAlgebra.mkAlgHom R M
        (TensorAlgebra.ι R (parabolicSymbolMap hAB q x)) := by
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using parabolicProjection_ι hAB q x

/-- A generator `b` of `B` which normalizes `A` passes through the projection on the left. -/
theorem parabolicProjection_ι_coe_mul {b : B} (hb : ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) (u : U L) :
    parabolicProjection hAB q (ιᵤ (b : L) * u) = ιᵤ (q b) * parabolicProjection hAB q u := by
  have hι : ιᵤ (b : L) = map R B.incl (ιᵤ b) := by rw [map_ι, coe_incl]
  have h := apply_map_incl_parabolicProjection_id hAB
    (parabolicProjection hAB q ∘ₗ LinearMap.mulLeft R (ιᵤ (b : L))) (fun x hx u ↦ by
      have hc : ιᵤ (b : L) * (ιᵤ x * u) = ιᵤ ⁅(b : L), x⁆ * u + ιᵤ x * (ιᵤ (b : L) * u) := by
        rw [LieHom.map_lie, Ring.lie_def, sub_mul, mul_assoc, mul_assoc, sub_add_cancel]
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hc, map_add,
        parabolicProjection_ι_mul_of_mem hAB q (hb x hx),
        parabolicProjection_ι_mul_of_mem hAB q hx, add_zero]) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, hι, ← map_mul, parabolicProjection_map_incl, map_mul, map_ι,
    map_parabolicProjection_id] at h
  rw [hι, ← h]

/-! ### The centre -/

/-- The projection is multiplicative, in the opposite order, against a central factor. -/
theorem parabolicProjection_mul_of_mem_center {z : U L} (hz : z ∈ Subalgebra.center R (U L))
    (u : U L) : parabolicProjection hAB q (u * z) =
      parabolicProjection hAB q z * parabolicProjection hAB q u := by
  have h := apply_map_incl_parabolicProjection_id hAB
    (parabolicProjection hAB q ∘ₗ LinearMap.mulRight R z) (fun x hx u ↦ by
      simpa [mul_assoc] using parabolicProjection_ι_mul_of_mem hAB q hx (u * z)) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulRight_apply, Subalgebra.mem_center_iff.mp hz, parabolicProjection_mul_map_incl,
    map_parabolicProjection_id] at h
  exact h.symm

/-- If every element of `M` lifts to an element of `B` normalizing `A`, the projection maps the
centre of `U(L)` into the centre of `U(M)`. -/
theorem parabolicProjection_mem_center
    (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) {z : U L}
    (hz : z ∈ Subalgebra.center R (U L)) :
    parabolicProjection hAB q z ∈ Subalgebra.center R (U M) := by
  refine (mem_center_iff_forall_lie_ι R M).mpr fun m ↦ ?_
  obtain ⟨b, rfl, hb⟩ := hq m
  have hb' : parabolicProjection hAB q (ιᵤ (b : L)) = ιᵤ (q b) := by
    rw [parabolicProjection_ι, parabolicSymbolMap_coe]
  rw [← hb', Ring.lie_def, ← parabolicProjection_mul_of_mem_center hAB q hz, hb',
    parabolicProjection_ι_coe_mul hAB q hb, sub_self]

/-- **The relative Harish-Chandra homomorphism** `Z(U(L)) → Z(U(M))` attached to a parabolic
decomposition `L = A ⊕ B`, with `A` and `B` free, and a homomorphism `q : B → M` for which every
element of `M` lifts to an element of `B` normalizing `A`: the restriction of
`TauCeti.UniversalEnvelopingAlgebra.parabolicProjection` to the centres. No `ρ`-shift is made. -/
noncomputable def parabolicCenterHom
    (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) :
    Subalgebra.center R (U L) →ₐ[R] Subalgebra.center R (U M) :=
  AlgHom.ofLinearMap
    ((parabolicProjection hAB q).restrict (p := (Subalgebra.center R (U L)).toSubmodule)
      (q := (Subalgebra.center R (U M)).toSubmodule)
      fun _ hz ↦ parabolicProjection_mem_center hAB q hq hz)
    (Subtype.ext (parabolicProjection_one hAB q)) fun z w ↦ Subtype.ext <| by
      have h := parabolicProjection_mul_of_mem_center hAB q z.property (w : U L)
      rw [Subalgebra.mem_center_iff.mp z.property] at h
      exact h

/-- The relative Harish-Chandra homomorphism is the restriction of the projection. -/
@[simp]
theorem coe_parabolicCenterHom_apply (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A)
    (z : Subalgebra.center R (U L)) :
    (parabolicCenterHom hAB q hq z : U M) = parabolicProjection hAB q z :=
  (rfl)

end Projection

/-! ### The leading term -/

/-- If every element of `M` lifts to an element of `B` normalizing `A`, the symbol map
`S(L) → S(M)` sends Lie invariants to Lie invariants. -/
theorem map_parabolicSymbolMap_mem_lieInvariants
    (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) {p : SymmetricAlgebra R L}
    (hp : p ∈ SymmetricAlgebra.lieInvariants R L L) :
    SymmetricAlgebra.map R (parabolicSymbolMap hAB q) p ∈
      SymmetricAlgebra.lieInvariants R M M := by
  refine SymmetricAlgebra.mem_lieInvariants.2 fun m ↦ ?_
  obtain ⟨b, rfl, hb⟩ := hq m
  have h : parabolicSymbolMap hAB q ∘ₗ LieModule.toEnd R L L (b : L) =
      LieModule.toEnd R M M (q b) ∘ₗ parabolicSymbolMap hAB q :=
    LinearMap.ext fun x ↦ parabolicSymbolMap_lie hAB q hb x
  rw [SymmetricAlgebra.lieModuleDerivation_apply,
    ← SymmetricAlgebra.map_apply_derivationOfEnd R _ h,
    ← SymmetricAlgebra.lieModuleDerivation_apply, SymmetricAlgebra.mem_lieInvariants.1 hp,
    map_zero]

/-- The algebra homomorphism `S(L)^L → S(M)^M` induced by the symbol map, for a homomorphism
`q : B → M` for which every element of `M` lifts to an element of `B` normalizing `A`. Over a
`ℚ`-algebra, with `A` and `B` free, it is the associated graded map of
`TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom` for the PBW filtrations, see
`TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom_lieInvariantsCenterEquiv_sub_mem`. -/
noncomputable def parabolicInvariantsHom
    (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A) :
    SymmetricAlgebra.lieInvariants R L L →ₐ[R] SymmetricAlgebra.lieInvariants R M M :=
  ((SymmetricAlgebra.map R (parabolicSymbolMap hAB q)).comp
    (SymmetricAlgebra.lieInvariants R L L).val).codRestrict _
      fun p ↦ map_parabolicSymbolMap_mem_lieInvariants hAB q hq p.property

/-- The homomorphism of rings of invariants is the restriction of the map `S(L) → S(M)`. -/
@[simp]
theorem coe_parabolicInvariantsHom_apply
    (hq : ∀ m, ∃ b : B, q b = m ∧ ∀ x ∈ A, ⁅(b : L), x⁆ ∈ A)
    (p : SymmetricAlgebra.lieInvariants R L L) :
    (parabolicInvariantsHom hAB q hq p : SymmetricAlgebra R M) =
      SymmetricAlgebra.map R (parabolicSymbolMap hAB q) p :=
  (rfl)

section Degree

variable [Module.Free R A] [Module.Free R B]

/-- The projection of `u ι(x)`: the component of `x` in `B` passes through, and the component `a`
in `A` contributes the projection of the commutator `⁅u, ι a⁆`. -/
private theorem exists_parabolicProjection_mul_ι_eq (u : U L) (x : L) :
    ∃ a : L, parabolicProjection hAB q (u * ιᵤ x) =
      parabolicProjection hAB q u * ιᵤ (parabolicSymbolMap hAB q x) +
        parabolicProjection hAB q (u * ιᵤ a - ιᵤ a * u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hAB.codisjoint x
  refine ⟨a, ?_⟩
  have hu := parabolicProjection_mul_ι_coe hAB q u ⟨b, hb⟩
  rw [← parabolicSymbolMap_coe hAB q] at hu
  rw [map_add, map_add, parabolicSymbolMap_of_mem hAB q ha, zero_add, mul_add, map_add, hu,
    map_sub, parabolicProjection_ι_mul_of_mem hAB q ha, sub_zero, add_comm]

/-- **The projection preserves PBW degree.** -/
theorem parabolicProjection_mem_pbwFiltration {n : ℕ} {u : U L} (hu : u ∈ pbwFiltration R L n) :
    parabolicProjection hAB q u ∈ pbwFiltration R M n := by
  induction n generalizing u with
  | zero =>
    rw [pbwFiltration_zero] at hu
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
    rw [parabolicProjection_algebraMap]
    exact algebraMap_mem_pbwFiltration R M r 0
  | succ n ih =>
    refine (pbwFiltration_le_iff R L
      (p := (pbwFiltration R M (n + 1)).comap (parabolicProjection hAB q))).2 (fun l hl ↦ ?_) hu
    induction l using List.reverseRecOn with
    | nil => simpa using one_mem_pbwFiltration R M (n + 1)
    | append_singleton l x _ =>
      have hw := prod_map_ι_mem_pbwFiltration R L (k := n) (l := l) (by simpa using hl)
      obtain ⟨a, heq⟩ := exists_parabolicProjection_mul_ι_eq hAB q (l.map ιᵤ).prod x
      rw [Submodule.mem_comap, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, heq]
      exact add_mem (mul_mem_pbwFiltration R M (ih hw) (ι_mem_pbwFiltration_one R M _))
        (pbwFiltration_mono R M n.le_succ (ih (by
          simpa using mul_sub_mul_mem_pbwFiltrationPrevious R L hw
            (ι_mem_pbwFiltration_one R L a))))

/-- The projection preserves strict PBW degree bounds. -/
theorem parabolicProjection_mem_pbwFiltrationPrevious {n : ℕ} {u : U L}
    (hu : u ∈ pbwFiltrationPrevious R L n) :
    parabolicProjection hAB q u ∈ pbwFiltrationPrevious R M n := by
  cases n with
  | zero =>
    rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    rw [hu, map_zero]
    exact zero_mem _
  | succ n =>
    rw [pbwFiltrationPrevious_succ] at hu ⊢
    exact parabolicProjection_mem_pbwFiltration hAB q hu

/-- **The leading term of the projection on a word** `ι x₁ ⋯ ι xₙ` is the word in the images of the
`xᵢ` under `TauCeti.UniversalEnvelopingAlgebra.parabolicSymbolMap`. -/
theorem parabolicProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious (l : List L) :
    parabolicProjection hAB q (l.map ιᵤ).prod -
        (l.map fun x ↦ ιᵤ (parabolicSymbolMap hAB q x)).prod ∈
      pbwFiltrationPrevious R M l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    obtain ⟨a, heq⟩ := exists_parabolicProjection_mul_ι_eq hAB q (l.map ιᵤ).prod x
    have hw := prod_map_ι_mem_pbwFiltration R L (l := l) le_rfl
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    rw [heq, add_sub_right_comm, ← sub_mul]
    refine add_mem (mul_mem_pbwFiltrationPrevious_left R M ih (ι_mem_pbwFiltration_one R M _)) ?_
    rw [pbwFiltrationPrevious_succ]
    refine parabolicProjection_mem_pbwFiltration hAB q ?_
    simpa using mul_sub_mul_mem_pbwFiltrationPrevious R L hw (ι_mem_pbwFiltration_one R L a)

/-- **The leading term of the projection on a symmetrization**, over a `ℚ`-algebra: for `p ∈ S(L)`
of degree at most `n`, the projection of the symmetrization of `p` agrees with the symmetrization of
the image of `p` under `S(L) → S(M)` up to PBW degree below `n`. -/
theorem parabolicProjection_pbwSymmetrizationMap_sub_mem_pbwFiltrationPrevious [Algebra ℚ R]
    {n : ℕ} {p : SymmetricAlgebra R L}
    (hp : p ∈ Algebra.wordFiltration (SymmetricAlgebra.ι R L) n) :
    parabolicProjection hAB q (pbwSymmetrizationMap R L p) -
        pbwSymmetrizationMap R M (SymmetricAlgebra.map R (parabolicSymbolMap hAB q) p) ∈
      pbwFiltrationPrevious R M n := by
  refine (Algebra.wordFiltration_le_iff _ (p := (pbwFiltrationPrevious R M n).comap
    (parabolicProjection hAB q ∘ₗ pbwSymmetrizationMap R L - pbwSymmetrizationMap R M ∘ₗ
      (SymmetricAlgebra.map R (parabolicSymbolMap hAB q)).toLinearMap))).2 (fun l hl ↦ ?_) hp
  refine pbwFiltrationPrevious_mono R M hl ?_
  have h₁ := parabolicProjection_mem_pbwFiltrationPrevious hAB q
    (pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious R L l)
  have h₂ := parabolicProjection_prod_map_ι_sub_mem_pbwFiltrationPrevious hAB q l
  have h₃ := pbwSymmetrizationMap_prod_map_ι_sub_mem_pbwFiltrationPrevious R M
    (l.map (parabolicSymbolMap hAB q))
  rw [List.length_map, List.map_map, List.map_map] at h₃
  rw [map_sub] at h₁
  convert sub_mem (add_mem h₁ h₂) h₃ using 1
  simp [map_list_prod, Function.comp_def]

end Degree

end TauCeti.UniversalEnvelopingAlgebra
