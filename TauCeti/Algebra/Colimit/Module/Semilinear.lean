/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Colimit.Module.Iterate
public import TauCeti.Algebra.Colimit.Ring.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Perfection of a semilinear endomorphism

For a semilinear endomorphism `F` over `σ : R →+* R`, the direct limit along `F` makes
`F` bijective. Its elements have the form `mk F n x`, representing the formal inverse
iterate of `x`. Multiplication by `r` at stage `n` uses `σ^[n] r`. In particular the
construction works over an imperfect base and for Witt Frobenius at finite length.

We use `Module.End.IterateColimit` on the underlying additive monoid. The resulting
`LinearMap.Perfection` carries a bijective semilinear endomorphism `frobenius`.
The theorem `LinearMap.Perfection.existsUnique_lift` gives the universal property
for equivariant linear maps to modules with bijective Frobenius. The construction
is functorial and kills exactly the locally nilpotent part of a module.

If every iterate of the scalar endomorphism sends a scalar to one regular on the module,
that scalar is regular on the perfection (`LinearMap.Perfection.isSMulRegular`).
For Frobenius this follows from regularity of the scalar itself (`IsSMulRegular.perfection`).

If `R → S` induces an isomorphism between the colimits of `R` along `σ` and of `S` along an
endomorphism `τ`, then `S ⊗ M` maps to the perfection of `M`
(`LinearMap.Perfection.exists_addMonoidHom_tmul_eq`). So a vector `m` with `1 ⊗ m = 0` is
killed by an iterate of `F` (`Function.Semiconj.exists_iterate_eq_zero_of_one_tmul_eq_zero`).

This is the Frobenius module perfection of Bhatt and Lurie, *A Riemann–Hilbert
correspondence in positive characteristic*, §§2 and 9.
-/

noncomputable section

open Function TensorProduct

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}
  (F : M →ₛₗ[σ] M)

/-- The additive direct limit along a semilinear endomorphism, with scalars twisted
at each stage. -/
public def Perfection : Type _ :=
  Module.End.IterateColimit F.toAddMonoidHom.toNatLinearMap

namespace Perfection

open Module.End.IterateColimit

public instance : AddCommMonoid F.Perfection :=
  inferInstanceAs (AddCommMonoid (Module.End.IterateColimit F.toAddMonoidHom.toNatLinearMap))

public instance {A : Type*} [AddCommGroup A] [Module R A] (T : A →ₛₗ[σ] A) :
    AddCommGroup T.Perfection :=
  inferInstanceAs (AddCommGroup (Module.End.IterateColimit T.toAddMonoidHom.toNatLinearMap))

/-- The additive map from the stage indexed by `n`. -/
public def mk (n : ℕ) : M →+ F.Perfection :=
  (Module.End.IterateColimit.mk F.toAddMonoidHom.toNatLinearMap n).toAddMonoidHom

variable {F}

/-- Every element comes from a finite stage. -/
public theorem exists_eq_mk (z : F.Perfection) : ∃ n x, z = mk F n x :=
  Module.End.IterateColimit.exists_eq_mk (T := F.toAddMonoidHom.toNatLinearMap) z

@[simp]
public theorem mk_succ_apply (n : ℕ) (x : M) : mk F (n + 1) (F x) = mk F n x :=
  Module.End.IterateColimit.mk_succ_apply (T := F.toAddMonoidHom.toNatLinearMap) n x

/-- Moving forward by any number of stages preserves the represented element. -/
@[simp]
public theorem mk_add_iterate_apply (n k : ℕ) (x : M) :
    mk F (n + k) (F^[k] x) = mk F n x := by
  -- Perfection unfolds to the iterate colimit, and the underlying ℕ-linear map
  -- acts by F, so its function iterates agree definitionally with those of F.
  simpa only [pow_apply_eq_iterate, mk] using!
    (Module.End.IterateColimit.mk_add_pow_apply (T := F.toAddMonoidHom.toNatLinearMap) n k x)

/-- Two representatives at one stage agree exactly when some iterate identifies them. -/
public theorem mk_eq_mk_iff {n : ℕ} {x y : M} :
    mk F n x = mk F n y ↔ ∃ k : ℕ, F^[k] x = F^[k] y := by
  -- The additive and natural-linear forgetful maps preserve the underlying function.
  simpa only [pow_apply_eq_iterate, mk] using!
    (Module.End.IterateColimit.mk_eq_mk_iff (T := F.toAddMonoidHom.toNatLinearMap)
      (n := n) (x := x) (y := y))

/-- A representative vanishes exactly when some iterate kills it. -/
public theorem mk_eq_zero_iff {n : ℕ} {x : M} :
    mk F n x = 0 ↔ ∃ k : ℕ, F^[k] x = 0 := by
  rw [← map_zero (mk F n), mk_eq_mk_iff]
  simp only [iterate_map_zero]

/-- Additive maps out of the perfection are determined by their restrictions to all stages. -/
@[ext]
public theorem addMonoidHom_ext {N : Type*} [AddCommMonoid N] {g h : F.Perfection →+ N}
    (he : ∀ n, g.comp (mk F n) = h.comp (mk F n)) : g = h := by
  ext z
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  exact DFunLike.congr_fun (he n) x

variable (F) in
/-- Compatible additive maps on the stages descend to the perfection. -/
public def liftAddHom {N : Type*} [AddCommMonoid N] (g : ℕ → M →+ N)
    (hg : ∀ n x, g (n + 1) (F x) = g n x) : F.Perfection →+ N :=
  (Module.End.IterateColimit.lift F.toAddMonoidHom.toNatLinearMap
    (fun n ↦ (g n).toNatLinearMap) hg).toAddMonoidHom

@[simp]
public theorem liftAddHom_mk {N : Type*} [AddCommMonoid N] (g : ℕ → M →+ N)
    (hg : ∀ n x, g (n + 1) (F x) = g n x) (n : ℕ) (x : M) :
    liftAddHom F g hg (mk F n x) = g n x :=
  lift_mk (T := F.toAddMonoidHom.toNatLinearMap) (fun n ↦ (g n).toNatLinearMap) hg n x

variable (F)

private theorem smul_compatible (r : R) (n : ℕ) (x : M) :
    ((mk F (n + 1)).comp (smulAddHom R M (σ^[n + 1] r))) (F x) =
      ((mk F n).comp (smulAddHom R M (σ^[n] r))) x := by
  simp only [AddMonoidHom.comp_apply, smulAddHom_apply, iterate_succ_apply',
    ← map_smulₛₗ, mk_succ_apply]

public instance instDistribSMul : DistribSMul R F.Perfection :=
  let action (r : R) := liftAddHom F (fun n ↦ (mk F n).comp (smulAddHom R M (σ^[n] r)))
    (by exact smul_compatible F r)
  { smul := fun r ↦ action r
    smul_add := fun r ↦ map_add (action r)
    smul_zero := fun r ↦ map_zero (action r) }

variable {F}

/-- Scalars act on the stage `n` through the `n`-fold iterate of the base endomorphism. -/
@[simp]
public theorem smul_mk (r : R) (n : ℕ) (x : M) :
    r • mk F n x = mk F n (σ^[n] r • x) := by
  -- The action is the lift of the stage maps, which evaluate by composition.
  exact liftAddHom_mk (F := F) (fun i ↦ (mk F i).comp (smulAddHom R M (σ^[i] r)))
    (smul_compatible F r) n x

variable (F)

public instance : Module R F.Perfection where
  smul_zero := smul_zero
  smul_add := smul_add
  one_smul z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [smul_mk, iterate_map_one, one_smul]
  mul_smul r s z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [smul_mk, smul_mk, smul_mk, iterate_map_mul, mul_smul]
  zero_smul z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [smul_mk, iterate_map_zero, zero_smul, map_zero]
  add_smul r s z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [smul_mk, smul_mk, smul_mk, iterate_map_add, add_smul, map_add]

/-- The canonical linear map to the perfection. -/
public def of : M →ₗ[R] F.Perfection where
  toFun := mk F 0
  map_add' := map_add _
  map_smul' r x := (smul_mk r 0 x).symm

@[simp]
public theorem mk_zero (x : M) : mk F 0 x = of F x := (rfl)

variable {F} in
/-- The representative of a stage-zero element at stage `n`. -/
public theorem of_eq_mk (n : ℕ) (x : M) : of F x = mk F n (F^[n] x) := by
  rw [← mk_zero, ← mk_add_iterate_apply 0 n x, zero_add]

@[simp]
public theorem liftAddHom_of {N : Type*} [AddCommMonoid N] (g : ℕ → M →+ N)
    (hg : ∀ n x, g (n + 1) (F x) = g n x) (x : M) :
    liftAddHom F g hg (of F x) = g 0 x :=
  liftAddHom_mk g hg 0 x

/-- The additive automorphism of the perfection induced by `F`. It sends `mk F n x` to
`mk F n (F x)`, and its inverse sends `mk F n x` to `mk F (n + 1) x`. -/
public def frobeniusEquiv : F.Perfection ≃+ F.Perfection :=
  (linearEquiv F.toAddMonoidHom.toNatLinearMap).toAddEquiv

private theorem frobeniusEquiv_mk (n : ℕ) (x : M) :
    frobeniusEquiv F (mk F n x) = mk F n (F x) :=
  linearEquiv_mk (T := F.toAddMonoidHom.toNatLinearMap) n x

/-- The induced semilinear endomorphism. Its underlying additive map is invertible
even if the base endomorphism is not. -/
public def frobenius : F.Perfection →ₛₗ[σ] F.Perfection where
  toFun := frobeniusEquiv F
  map_add' := map_add _
  map_smul' r z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [smul_mk, frobeniusEquiv_mk, frobeniusEquiv_mk, smul_mk, map_smulₛₗ,
      ← iterate_succ_apply, iterate_succ_apply']

variable {F}

@[simp]
public theorem frobenius_mk (n : ℕ) (x : M) :
    frobenius F (mk F n x) = mk F n (F x) :=
  frobeniusEquiv_mk F n x

@[simp]
public theorem frobenius_of (x : M) : frobenius F (of F x) = of F (F x) :=
  frobenius_mk 0 x

/-- The canonical map intertwines the original and perfected operators. -/
public theorem semiconj_of (F : M →ₛₗ[σ] M) : Semiconj (of F) F (frobenius F) :=
  fun x ↦ (frobenius_of x).symm

/-- Frobenius becomes bijective on the perfection. -/
public theorem frobenius_bijective (F : M →ₛₗ[σ] M) : Bijective (frobenius F) :=
  (frobeniusEquiv F).bijective

/-- Applying Frobenius `n` times clears the stage index. -/
@[simp]
public theorem iterate_frobenius_mk (n : ℕ) (x : M) :
    (frobenius F)^[n] (mk F n x) = of F x := by
  induction n with
  | zero => exact mk_zero F x
  | succ n ih => rw [iterate_succ_apply, frobenius_mk, mk_succ_apply, ih]

@[simp]
public theorem frobeniusEquiv_apply (z : F.Perfection) :
    frobeniusEquiv F z = frobenius F z := (rfl)

@[simp]
public theorem frobeniusEquiv_symm_frobenius (z : F.Perfection) :
    (frobeniusEquiv F).symm (frobenius F z) = z :=
  (frobeniusEquiv F).symm_apply_apply z

@[simp]
public theorem frobenius_frobeniusEquiv_symm (z : F.Perfection) :
    frobenius F ((frobeniusEquiv F).symm z) = z :=
  (frobeniusEquiv F).apply_symm_apply z

@[simp]
public theorem frobeniusEquiv_symm_mk (n : ℕ) (x : M) :
    (frobeniusEquiv F).symm (mk F n x) = mk F (n + 1) x :=
  linearEquiv_symm_mk (T := F.toAddMonoidHom.toNatLinearMap) n x

@[simp]
public theorem frobeniusEquiv_symm_of (x : M) :
    (frobeniusEquiv F).symm (of F x) = mk F 1 x :=
  frobeniusEquiv_symm_mk 0 x

/-- The canonical map identifies exactly the pairs eventually equal under Frobenius. -/
public theorem of_eq_of_iff {x y : M} :
    of F x = of F y ↔ ∃ n : ℕ, F^[n] x = F^[n] y := by
  rw [← mk_zero, ← mk_zero, mk_eq_mk_iff]

/-- Perfection kills exactly the elements killed by some iterate. -/
public theorem of_eq_zero_iff {x : M} : of F x = 0 ↔ ∃ n : ℕ, F^[n] x = 0 := by
  rw [← mk_zero, mk_eq_zero_iff]

/-- The perfection vanishes precisely for locally nilpotent Frobenius. -/
public theorem subsingleton_iff :
    Subsingleton F.Perfection ↔ ∀ x, ∃ n : ℕ, F^[n] x = 0 := by
  refine ⟨fun h x ↦ of_eq_zero_iff.mp (h.elim (of F x) 0), fun h ↦ ?_⟩
  have hz (z : F.Perfection) : z = 0 := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    exact mk_eq_zero_iff.mpr (h x)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

section UniversalProperty

variable {N : Type*} [AddCommMonoid N] [Module R N] {G : N →ₛₗ[σ] N}

/-- Linear maps out of the perfection are determined by their values on all stages. -/
@[ext]
public theorem linearMap_ext {g h : F.Perfection →ₗ[R] N}
    (he : ∀ n x, g (mk F n x) = h (mk F n x)) : g = h :=
  LinearMap.toAddMonoidHom_injective (addMonoidHom_ext fun n ↦ AddMonoidHom.ext (he n))

/-- Equivariant linear maps to a module with injective Frobenius are determined by
their restriction to stage zero. -/
public theorem hom_ext (hG : Injective G) {g h : F.Perfection →ₗ[R] N}
    (hg : Semiconj g (frobenius F) G) (hh : Semiconj h (frobenius F) G)
    (he : ∀ x, g (of F x) = h (of F x)) : g = h := by
  apply linearMap_ext
  intro n x
  apply hG.iterate n
  rw [← hg.iterate_right n _, ← hh.iterate_right n _, iterate_frobenius_mk, he]

variable (hG : Bijective G) (f : M →ₗ[R] N) (hf : Semiconj f F G)

include hG hf in
private theorem exists_lift :
    ∃ g : F.Perfection →ₗ[R] N, ∀ n x, G^[n] (g (mk F n x)) = f x := by
  let e (n : ℕ) : N ≃+ N :=
    { Equiv.ofBijective (G^[n]) (hG.iterate n) with
      map_add' := iterate_map_add G n }
  let a (n : ℕ) := (e n).symm.toAddMonoidHom.comp f.toAddMonoidHom
  have ha (n : ℕ) (x : M) : G^[n] (a n x) = f x :=
    (e n).apply_symm_apply (f x)
  have hc (n : ℕ) (x : M) : a (n + 1) (F x) = a n x := by
    apply hG.1.iterate (n + 1)
    rw [ha, hf x, iterate_succ_apply', ha]
  let g := liftAddHom F a hc
  have hg (n : ℕ) (x : M) : G^[n] (g (mk F n x)) = f x := by
    simp only [g, liftAddHom_mk, ha]
  refine ⟨{ toFun := g, map_add' := map_add g, map_smul' := ?_ }, hg⟩
  intro r z
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  apply hG.1.iterate n
  rw [smul_mk, hg, map_smul, TauCeti.iterate_map_smulₛₗ G, hg, RingHom.id_apply]

/-- The extension of an equivariant linear map to a target with bijective Frobenius. -/
public def lift (hG : Bijective G) (f : M →ₗ[R] N) (hf : Semiconj f F G) :
    F.Perfection →ₗ[R] N :=
  (exists_lift hG f hf).choose

/-- Evaluation at stage `n` is the unique preimage under the `n`-fold target Frobenius. -/
@[simp]
public theorem iterate_lift_mk (n : ℕ) (x : M) :
    G^[n] (lift hG f hf (mk F n x)) = f x :=
  (exists_lift hG f hf).choose_spec n x

@[simp]
public theorem lift_of (x : M) : lift hG f hf (of F x) = f x :=
  iterate_lift_mk hG f hf 0 x

public theorem semiconj_lift : Semiconj (lift hG f hf) (frobenius F) G := by
  intro z
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  apply hG.1.iterate n
  rw [frobenius_mk, iterate_lift_mk, hf x, ← iterate_succ_apply, iterate_succ_apply',
    iterate_lift_mk]

/-- A linear map intertwining Frobenius extends uniquely to the perfection whenever
the target Frobenius is bijective. -/
public theorem existsUnique_lift (hG : Bijective G) (f : M →ₗ[R] N) (hf : Semiconj f F G) :
    ∃! g : F.Perfection →ₗ[R] N, Semiconj g (frobenius F) G ∧ ∀ x, g (of F x) = f x :=
  ⟨lift hG f hf, ⟨semiconj_lift hG f hf, lift_of hG f hf⟩, fun _ hh ↦
    hom_ext hG.1 hh.1 (semiconj_lift hG f hf) fun x ↦ (hh.2 x).trans (lift_of hG f hf x).symm⟩

end UniversalProperty

section Functoriality

variable {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {G : N →ₛₗ[σ] N} {H : P →ₛₗ[σ] P}
  (f : M →ₗ[R] N) (hf : Semiconj f F G)

/-- The induced linear map of perfections for a Frobenius-equivariant map. -/
public def map (f : M →ₗ[R] N) (hf : Semiconj f F G) : F.Perfection →ₗ[R] G.Perfection :=
  lift (F := F) (frobenius_bijective G) ((of G).comp f) ((semiconj_of G).comp_left hf)

public theorem semiconj_map :
    Semiconj (map f hf) (frobenius F) (frobenius G) :=
  semiconj_lift (F := F) (frobenius_bijective G) ((of G).comp f)
    ((semiconj_of G).comp_left hf)

@[simp]
public theorem map_of (x : M) : map f hf (of F x) = of G (f x) :=
  lift_of (F := F) (frobenius_bijective G) ((of G).comp f)
    ((semiconj_of G).comp_left hf) x

@[simp]
public theorem map_mk (n : ℕ) (x : M) : map f hf (mk F n x) = mk G n (f x) := by
  apply (frobenius_bijective G).1.iterate n
  rw [map, iterate_lift_mk, iterate_frobenius_mk, LinearMap.comp_apply]

@[simp]
public theorem map_id (F : M →ₛₗ[σ] M) :
    map (F := F) (G := F) LinearMap.id (fun _ ↦ rfl) = LinearMap.id := by
  apply linearMap_ext
  intro n x
  exact map_mk LinearMap.id (F := F) (G := F) (fun _ ↦ rfl) n x

/-- Perfection preserves composition of equivariant maps. -/
public theorem map_comp (g : N →ₗ[R] P) (hg : Semiconj g G H) :
    map (F := F) (G := H) (g.comp f) (hg.comp_left hf) = (map g hg).comp (map f hf) := by
  apply linearMap_ext
  intro n x
  simp

end Functoriality

/-- Passing to the perfection embeds the original module exactly for injective Frobenius. -/
public theorem of_injective_iff : Injective (of F) ↔ Injective F := by
  refine ⟨fun h x y he ↦ h (of_eq_of_iff.mpr ⟨1, he⟩), fun h x y he ↦ ?_⟩
  obtain ⟨n, hn⟩ := of_eq_of_iff.mp he
  exact h.iterate n hn

/-- Surjectivity of Frobenius supplies representatives at stage zero. -/
public theorem of_surjective (hF : Surjective F) : Surjective (of F) := by
  intro z
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  obtain ⟨y, rfl⟩ := hF.iterate n x
  exact ⟨y, of_eq_mk n y⟩

/-- The canonical map is an isomorphism exactly when Frobenius is already bijective. -/
public theorem of_bijective_iff : Bijective (of F) ↔ Bijective F := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨of_injective_iff.mpr h.1, of_surjective h.2⟩⟩
  rw [← h.of_comp_iff' F, (semiconj_of F).comp_eq]
  exact (frobenius_bijective F).comp h

/-- A scalar acts injectively on the perfection if every iterate of the scalar
endomorphism sends it to a scalar acting injectively on the original module. -/
public theorem isSMulRegular {w : R} (hw : ∀ n, IsSMulRegular M (σ^[n] w)) :
    IsSMulRegular F.Perfection w := by
  intro a b h
  dsimp only at h
  obtain ⟨i, x, rfl⟩ := exists_eq_mk a
  obtain ⟨j, y, rfl⟩ := exists_eq_mk b
  rw [← mk_add_iterate_apply i j x, ← mk_add_iterate_apply j i y, Nat.add_comm j i] at h ⊢
  rw [smul_mk, smul_mk, mk_eq_mk_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [TauCeti.iterate_map_smulₛₗ F, TauCeti.iterate_map_smulₛₗ F,
    ← Function.iterate_add_apply] at hk
  exact mk_eq_mk_iff.mpr ⟨k, hw (k + (i + j)) hk⟩

/-- If `R → S` induces an isomorphism between the colimits of `R` along `σ` and of `S` along `τ`,
then `S ⊗ M` maps to the perfection of a `σ`-semilinear endomorphism `F` of `M`, by
`s ⊗ x ↦ F⁻ᵏ (t • Fᵏ x)` for every `t : R` that lifts `τᵏ s`. In particular `1 ⊗ x` goes to the
class of `x`. -/
public theorem exists_addMonoidHom_tmul_eq {R S M : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] {σ : R →+* R} {τ : S →+* S}
    (F : M →ₛₗ[σ] M) (h : Semiconj (algebraMap R S) σ τ)
    (hbij : Bijective (RingHom.IterateColimit.map σ τ (algebraMap R S) h)) :
    ∃ Ψ : S ⊗[R] M →+ F.Perfection, ∀ {s : S} {k : ℕ} {t : R}, τ^[k] s = algebraMap R S t →
      ∀ x : M, Ψ (s ⊗ₜ x) = mk F k (t • F^[k] x) := by
  -- The value `F⁻ⁿ (r • Fⁿ x)` depends only on `x` and the element `τ⁻ⁿ r` of the colimit.
  have hmk {n k : ℕ} {r t : R} (hrt : algebraMap R S (σ^[k] r) = algebraMap R S (σ^[n] t))
      (x : M) : mk F n (r • F^[n] x) = mk F k (t • F^[k] x) := by
    obtain ⟨l, hl⟩ := (RingHom.IterateColimit.map_injective_iff _ h).1 hbij.1 _ _ ⟨0, hrt⟩
    rw [← mk_add_iterate_apply n k, ← mk_add_iterate_apply k n, add_comm k n, mk_eq_mk_iff]
    refine ⟨l, ?_⟩
    simp only [TauCeti.iterate_map_smulₛₗ F, hl, ← iterate_add_apply, add_comm k n]
  choose n r hr using (RingHom.IterateColimit.map_surjective_iff _ h).1 hbij.2
  have hlift {s : S} {k : ℕ} {t : R} (ht : τ^[k] s = algebraMap R S t) (l : ℕ) :
      algebraMap R S (σ^[l] t) = τ^[l + k] s := by
    rw [h.iterate_right l t, ← ht, iterate_add_apply]
  have hψ {s : S} {k : ℕ} {t : R} (ht : τ^[k] s = algebraMap R S t) (x : M) :
      mk F (n s) (r s • F^[n s] x) = mk F k (t • F^[k] x) :=
    hmk (by rw [hlift (hr s), hlift ht, add_comm]) x
  let ψ : S →+ M →+ F.Perfection :=
    { toFun s :=
        { toFun x := mk F (n s) (r s • F^[n s] x)
          map_zero' := by simp
          map_add' x y := by rw [iterate_map_add, smul_add, map_add] }
      map_zero' := AddMonoidHom.ext fun x ↦ (hψ (k := 0) (t := 0) (by simp) x).trans (by simp)
      map_add' s s' := AddMonoidHom.ext fun x ↦ by
        refine (hψ (k := n s + n s') (t := σ^[n s'] (r s) + σ^[n s] (r s')) ?_ x).trans ?_
        · rw [map_add, hlift (hr s), hlift (hr s'), add_comm (n s'), iterate_map_add]
        · rw [add_smul, map_add]
          refine congrArg₂ _ (hψ ?_ x).symm (hψ ?_ x).symm
          · rw [hlift (hr s), add_comm]
          · rw [hlift (hr s')] }
  refine ⟨TensorProduct.liftAddHom ψ fun a s x ↦ ?_, fun ht x ↦
    (TensorProduct.liftAddHom_tmul ψ _ _ x).trans (hψ ht x)⟩
  refine (hψ (k := n s) (t := σ^[n s] a * r s) ?_ x).trans ?_
  · rw [Algebra.smul_def, iterate_map_mul, map_mul, h.iterate_right, hr]
  · exact congrArg _ (by rw [TauCeti.iterate_map_smulₛₗ F, smul_smul, mul_comm])

/-- Let `R → S` induce an isomorphism between the colimits of `R` along `σ` and of `S` along `τ`,
and let `F` be a `σ`-semilinear endomorphism of `M`. If `1 ⊗ m = 0` in `S ⊗ M`, then `m` is killed
by an iterate of `F`. -/
public theorem _root_.Function.Semiconj.exists_iterate_eq_zero_of_one_tmul_eq_zero
    {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M]
    {σ : R →+* R} {τ : S →+* S}
    (h : Semiconj (algebraMap R S) σ τ)
    (hbij : Bijective (RingHom.IterateColimit.map σ τ (algebraMap R S) h)) (F : M →ₛₗ[σ] M) {m : M}
    (hm : (1 : S) ⊗ₜ[R] m = 0) : ∃ n : ℕ, F^[n] m = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_addMonoidHom_tmul_eq F h hbij
  have h₀ := hΨ (s := 1) (k := 0) (t := 1) (by simp) m
  rw [hm, map_zero, iterate_zero_apply, one_smul, mk_zero] at h₀
  exact of_eq_zero_iff.1 h₀.symm

end Perfection
end LinearMap

public section

/-- If `F` is semilinear over the Frobenius of a commutative semiring of exponential
characteristic `p`, then any scalar regular on `M` is regular on the perfection of `F`. -/
theorem IsSMulRegular.perfection {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {p : ℕ} [ExpChar R p] {w : R} (hw : IsSMulRegular M w)
    (F : M →ₛₗ[frobenius R p] M) : IsSMulRegular F.Perfection w := by
  exact LinearMap.Perfection.isSMulRegular (F := F) fun n ↦ by
    rw [iterate_frobenius]
    exact hw.pow _

end
