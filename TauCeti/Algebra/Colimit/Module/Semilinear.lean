/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.Module.Iterate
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

This is the Frobenius module perfection of Bhatt and Lurie, *A Riemann–Hilbert
correspondence in positive characteristic*, §§2 and 9.
-/

noncomputable section

open Function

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
public theorem exists_mk (z : F.Perfection) : ∃ n x, z = mk F n x :=
  exists_eq_mk (T := F.toAddMonoidHom.toNatLinearMap) z

@[simp]
public theorem mk_succ_apply (n : ℕ) (x : M) : mk F (n + 1) (F x) = mk F n x :=
  Module.End.IterateColimit.mk_succ_apply (T := F.toAddMonoidHom.toNatLinearMap) n x

/-- Two representatives at one stage agree exactly when some iterate identifies them. -/
public theorem mk_eq_mk_iff {n : ℕ} {x y : M} :
    mk F n x = mk F n y ↔ ∃ k : ℕ, F^[k] x = F^[k] y := by
  -- The additive and natural-linear forgetful maps preserve the underlying function.
  simpa only [pow_apply_eq_iterate, mk] using!
    (Module.End.IterateColimit.mk_eq_mk_iff (T := F.toAddMonoidHom.toNatLinearMap)
      (n := n) (x := x) (y := y))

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

public instance instDistribSMul : DistribSMul R F.Perfection :=
  let action (r : R) := liftAddHom F (fun n ↦ (mk F n).comp (smulAddHom R M (σ^[n] r)))
    fun n x ↦ by
      simp only [AddMonoidHom.comp_apply, smulAddHom_apply, iterate_succ_apply',
        ← map_smulₛₗ, mk_succ_apply]
  { smul := fun r ↦ action r
    smul_add := fun r ↦ map_add (action r)
    smul_zero := fun r ↦ map_zero (action r) }

variable {F}

/-- Scalars act on the stage `n` through the `n`-fold iterate of the base endomorphism. -/
@[simp]
public theorem smul_mk (r : R) (n : ℕ) (x : M) :
    r • mk F n x = mk F n (σ^[n] r • x) := by
  -- Reduce the scalar action to the additive lift defining it.
  dsimp only [HSMul.hSMul, SMul.smul, instDistribSMul]
  erw [liftAddHom_mk]
  rw [AddMonoidHom.comp_apply, smulAddHom_apply]
  rfl

variable (F)

public instance : Module R F.Perfection where
  smul_zero := smul_zero
  smul_add := smul_add
  one_smul z := by
    obtain ⟨n, x, rfl⟩ := exists_mk z
    rw [smul_mk, iterate_map_one, one_smul]
  mul_smul r s z := by
    obtain ⟨n, x, rfl⟩ := exists_mk z
    rw [smul_mk, smul_mk, smul_mk, iterate_map_mul, mul_smul]
  zero_smul z := by
    obtain ⟨n, x, rfl⟩ := exists_mk z
    rw [smul_mk, iterate_map_zero, zero_smul, map_zero]
  add_smul r s z := by
    obtain ⟨n, x, rfl⟩ := exists_mk z
    rw [smul_mk, smul_mk, smul_mk, iterate_map_add, add_smul, map_add]

/-- The canonical linear map to the perfection. -/
public def of : M →ₗ[R] F.Perfection where
  toFun := mk F 0
  map_add' := map_add _
  map_smul' r x := (smul_mk r 0 x).symm

@[simp]
public theorem mk_zero (x : M) : mk F 0 x = of F x := (rfl)

@[simp]
public theorem liftAddHom_of {N : Type*} [AddCommMonoid N] (g : ℕ → M →+ N)
    (hg : ∀ n x, g (n + 1) (F x) = g n x) (x : M) :
    liftAddHom F g hg (of F x) = g 0 x :=
  liftAddHom_mk g hg 0 x

/-- The additive automorphism shifting representatives along the system. -/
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
    obtain ⟨n, x, rfl⟩ := exists_mk z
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
public theorem bijective_frobenius (F : M →ₛₗ[σ] M) : Bijective (frobenius F) :=
  (frobeniusEquiv F).bijective

/-- Applying Frobenius `n` times clears the stage index. -/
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
  rw [← map_zero (of F), of_eq_of_iff]
  simp only [iterate_map_zero]

/-- The perfection vanishes precisely for locally nilpotent Frobenius. -/
public theorem subsingleton_iff :
    Subsingleton F.Perfection ↔ ∀ x, ∃ n : ℕ, F^[n] x = 0 := by
  simp only [← of_eq_zero_iff]
  refine ⟨fun h x ↦ h.elim _ _, fun h ↦ ?_⟩
  have hz (z : F.Perfection) : z = 0 := by
    obtain ⟨n, x, rfl⟩ := exists_mk z
    apply (bijective_frobenius F).1.iterate n
    rw [iterate_frobenius_mk, iterate_map_zero, h]
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

section UniversalProperty

variable {N : Type*} [AddCommMonoid N] [Module R N] {G : N →ₛₗ[σ] N}

/-- Equivariant linear maps to a module with injective Frobenius are determined by
their restriction to stage zero. -/
public theorem hom_ext (hG : Injective G) {g h : F.Perfection →ₗ[R] N}
    (hg : Semiconj g (frobenius F) G) (hh : Semiconj h (frobenius F) G)
    (he : ∀ x, g (of F x) = h (of F x)) : g = h := by
  apply LinearMap.ext
  intro z
  obtain ⟨n, x, rfl⟩ := exists_mk z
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
  obtain ⟨n, x, rfl⟩ := exists_mk z
  apply hG.1.iterate n
  rw [smul_mk, hg, map_smul, TauCeti.iterate_map_smulₛₗ G, hg, RingHom.id_apply]

/-- A linear map intertwining Frobenius extends uniquely to the perfection whenever
the target Frobenius is bijective. -/
public theorem existsUnique_lift (hG : Bijective G) (f : M →ₗ[R] N) (hf : Semiconj f F G) :
    ∃! g : F.Perfection →ₗ[R] N, Semiconj g (frobenius F) G ∧ ∀ x, g (of F x) = f x := by
  obtain ⟨g, hg⟩ := exists_lift hG f hf
  have hcomm : Semiconj g (frobenius F) G := by
    intro z
    obtain ⟨n, x, rfl⟩ := exists_mk z
    apply hG.1.iterate n
    rw [frobenius_mk, hg, hf x, ← iterate_succ_apply, iterate_succ_apply', hg]
  have hzero (x : M) : g (of F x) = f x := hg 0 x
  exact ⟨g, ⟨hcomm, hzero⟩, fun h hh ↦ hom_ext hG.1 hh.1 hcomm fun x ↦
    (hh.2 x).trans (hzero x).symm⟩

/-- The extension of an equivariant linear map to a target with bijective Frobenius. -/
public def lift (hG : Bijective G) (f : M →ₗ[R] N) (hf : Semiconj f F G) :
    F.Perfection →ₗ[R] N :=
  (existsUnique_lift hG f hf).exists.choose

public theorem semiconj_lift : Semiconj (lift hG f hf) (frobenius F) G :=
  (existsUnique_lift hG f hf).exists.choose_spec.1

@[simp]
public theorem lift_of (x : M) : lift hG f hf (of F x) = f x :=
  (existsUnique_lift hG f hf).exists.choose_spec.2 x

/-- Evaluation at stage `n` is the unique preimage under the `n`-fold target Frobenius. -/
public theorem iterate_lift_mk (n : ℕ) (x : M) :
    G^[n] (lift hG f hf (mk F n x)) = f x := by
  rw [← (semiconj_lift hG f hf).iterate_right n _, iterate_frobenius_mk, lift_of]

end UniversalProperty

section Functoriality

variable {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {G : N →ₛₗ[σ] N} {H : P →ₛₗ[σ] P}
  (f : M →ₗ[R] N) (hf : Semiconj f F G)

/-- The induced linear map of perfections for a Frobenius-equivariant map. -/
public def map (f : M →ₗ[R] N) (hf : Semiconj f F G) : F.Perfection →ₗ[R] G.Perfection :=
  lift (F := F) (bijective_frobenius G) ((of G).comp f) ((semiconj_of G).comp_left hf)

public theorem semiconj_map :
    Semiconj (map f hf) (frobenius F) (frobenius G) :=
  semiconj_lift (F := F) (bijective_frobenius G) ((of G).comp f)
    ((semiconj_of G).comp_left hf)

@[simp]
public theorem map_of (x : M) : map f hf (of F x) = of G (f x) :=
  lift_of (F := F) (bijective_frobenius G) ((of G).comp f)
    ((semiconj_of G).comp_left hf) x

@[simp]
public theorem map_mk (n : ℕ) (x : M) : map f hf (mk F n x) = mk G n (f x) := by
  apply (bijective_frobenius G).1.iterate n
  rw [← (semiconj_map f hf).iterate_right n _, iterate_frobenius_mk,
    iterate_frobenius_mk, map_of]

@[simp]
public theorem map_id (F : M →ₛₗ[σ] M) :
    map (F := F) (G := F) LinearMap.id (fun _ ↦ rfl) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨n, x, rfl⟩ := exists_mk z
  exact map_mk LinearMap.id (F := F) (G := F) (fun _ ↦ rfl) n x

/-- Perfection preserves composition of equivariant maps. -/
public theorem map_comp (g : N →ₗ[R] P) (hg : Semiconj g G H) :
    map (F := F) (G := H) (g.comp f) (hg.comp_left hf) = (map g hg).comp (map f hf) := by
  apply LinearMap.ext
  intro z
  obtain ⟨n, x, rfl⟩ := exists_mk z
  simp

end Functoriality

/-- Passing to the perfection embeds the original module exactly for injective Frobenius. -/
public theorem injective_of_iff : Injective (of F) ↔ Injective F := by
  refine ⟨fun h x y he ↦ h (of_eq_of_iff.mpr ⟨1, he⟩), fun h x y he ↦ ?_⟩
  obtain ⟨n, hn⟩ := of_eq_of_iff.mp he
  exact h.iterate n hn

/-- Surjectivity of Frobenius supplies representatives at stage zero. -/
public theorem surjective_of (hF : Surjective F) : Surjective (of F) := by
  intro z
  obtain ⟨n, x, rfl⟩ := exists_mk z
  obtain ⟨y, rfl⟩ := hF.iterate n x
  refine ⟨y, ?_⟩
  apply (bijective_frobenius F).1.iterate n
  rw [iterate_frobenius_mk, (semiconj_of F).iterate_right n y]

/-- The canonical map is an isomorphism exactly when Frobenius is already bijective. -/
public theorem bijective_of_iff : Bijective (of F) ↔ Bijective F := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨injective_of_iff.mpr h.1, surjective_of h.2⟩⟩
  rw [← h.of_comp_iff' F, (semiconj_of F).comp_eq]
  exact (bijective_frobenius F).comp h

end Perfection
end LinearMap
